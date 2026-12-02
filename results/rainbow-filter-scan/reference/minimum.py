"""Exact rational decisions for minimum angular length. Optional installed z3-solver.
The general decision can be very expensive. Bounds are on z=tan(Delta/4).
None denotes impossible; (l,h) brackets the minimum. A timeout raises, never votes.
Window endpoints, constants and geometry are rational. Precision and timeout are nonnegative integers.
"""
from fractions import Fraction as F
from itertools import product
from rainbow import allowed, rational


def _count(value, name):
    q = rational(value, name)
    if q.denominator != 1 or q < 0:
        raise ValueError(f"{name} requires a nonnegative integer")
    return q.numerator


def bracket(low, high, constant, bits, timeout_ms=None):
    bits = _count(bits, "bits")
    if timeout_ms is not None:
        timeout_ms = _count(timeout_ms, "timeout_ms")
    low, high, c = map(rational, (low, high, constant))
    if not 0 < low <= high or c <= 0 or bits < 0:
        raise ValueError("invalid window, constant or precision")
    if low*low < 3*c*c:
        return None
    if low == high:
        return F(0), F(0)
    k2 = 3*c*c
    if 2*high*high <= 9*c*c:
        # cos(angle difference) = (k2 + sqrt((L^2-k2)(H^2-k2)))/(LH).
        def enough(t):
            cos_delta = (1-6*t*t+t**4)/(1+t*t)**2
            rhs = low*high*cos_delta-k2
            return rhs <= 0 or rhs*rhs <= (low*low-k2)*(high*high-k2)
        return _bisect(bits, enough)
    return _bisect(bits, lambda t: feasible(low,high,c,t,timeout_ms=timeout_ms))


def feasible(low, high, c, t, *, geometry=None, timeout_ms=None):
    """QF_NRA midpoint test for 0<=t<=1/2; optional fixed rational unit (axis,beam)."""
    if timeout_ms is not None:
        timeout_ms = _count(timeout_ms, "timeout_ms")
    import z3 as z
    low,high,c,t=map(rational,(low,high,c,t))
    if not 0<low<=high or c<=0 or not 0<=t<=F(1,2):
        raise ValueError("invalid decision parameters")
    bound = int(high/c)
    fs = [f for f in product(range(-bound, bound+1), repeat=3)
          if f > (0, 0, 0) and allowed(f) and sum(x*x for x in f)*c*c <= high*high]
    def rat(x):
        return z.Q(x.numerator, x.denominator)
    def dot(v, w):
        return sum(x*y for x, y in zip(v, w))
    def cross(a, b):
        return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))
    solver = z.SolverFor("QF_NRA")
    if timeout_ms is not None:
        solver.set(timeout=timeout_ms)
    axis, beam = z.Reals("a b c"), z.Reals("u v w")
    solver.add(dot(axis, axis)==1, dot(beam, beam)==1)
    if geometry is not None:
        for variables,values in zip((axis,beam),geometry,strict=True):
            for x,v in zip(variables,values,strict=True):
                solver.add(x==rat(rational(v,"geometry coordinate")))
    cosb, sinb = rat((1-t*t)/(1+t*t)), rat(2*t/(1+t*t))
    left, right = rat(c/high), rat(c/low)
    ranges = []
    larger = lambda x,y: z.If(x>=y, x, y)
    for j,f in enumerate(fs):
        q = dot(f,f)
        b = dot(axis,beam)*dot(axis,f)
        p = dot(beam,f)-b
        s = dot(cross(beam,axis),f)
        r, lo, hi = z.Reals(f"r{j} l{j} h{j}")
        solver.add(r>=0, r*r==p*p+s*s)
        # Endpoints are b+p cos(beta) +/- s sin(beta).
        spread = z.Abs(s)*sinb
        mid = b+p*cosb
        vmin = z.If(-p>=r*cosb, b-r, mid-spread)
        vmax = z.If(p>=r*cosb, b+r, mid+spread)
        solver.add(q*lo==larger(0,larger(vmin,-vmax)), q*hi==larger(vmax,-vmin))
        ranges.append((lo, hi))
    solver.add(z.Or(*[z.And(lo<=left,left<=hi) for lo,hi in ranges]))
    for _, h in ranges:
        solver.add(z.Implies(z.And(left<=h,h<right),
                   z.Or(*[z.And(lo<=h,h<hi) for lo,hi in ranges])))
    ans = solver.check()
    if ans == z.unknown:
        raise RuntimeError(solver.reason_unknown())
    return ans == z.sat



def _bisect(bits, decision):
    lo, hi = F(0), F(1,2)  # constructive pi/2 bound, tan(pi/8)<1/2
    for _ in range(bits):
        mid = (lo+hi)/2
        if decision(mid):
            hi=mid
        else:
            lo=mid
    return lo, hi
