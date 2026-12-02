"""Rational certificate path for finite nonempty observations on a single half-angle chart.
Physical axis must be a rational unit vector; beam can be any rational nonzero vector.
Return all E/(C*||beam||) as Fractions. All inputs are exact rationals.
"""
if __package__:
    from .rationals import _flag
else:
    from rationals import _flag
from itertools import product
from rainbow import allowed, cross, dot, rational


def has_root(poly, lo, hi):
    """Range of a linear or quadratic polynomial on a closed rational interval."""
    lo,hi = map(rational,(lo,hi))
    a,b,c = map(rational,poly)
    values = [a+t*(b+t*c) for t in (lo,hi)]
    if c:
        v = -b/(2*c)
        if lo < v < hi:
            values.append(a+v*(b+v*c))
    return min(values)<=0<=max(values)


def extra_root(poly, points, lo, hi):
    lo,hi = map(rational,(lo,hi))
    points = list(map(rational,points))
    a,b,c=map(rational,poly)
    if not (a or b or c):
        return lo<hi or lo not in points
    for t in points:
        while (b or c) and a+t*(b+t*c)==0:
            a,b,c=b+c*t,c,0
    return has_root((a,b,c),lo,hi)


def invert(window, constant, axis, beam, arc, points, complete=False):
    complete = _flag(complete, "complete")
    axis,beam=tuple(map(rational,axis)),tuple(map(rational,beam))
    lo,hi=map(rational,arc)
    L,H=map(rational,window)
    C=rational(constant,"energy constant")
    m=dot(beam,beam)
    points=sorted(set(map(rational,points)))
    if (len(axis)!=3 or len(beam)!=3 or dot(axis,axis)!=1 or not m or
        not 0<L<=H or C<=0 or not points or lo>points[0] or hi<points[-1]):
        raise ValueError("expected rational unit axis, nonzero beam and nonempty data on a valid arc")
    a=dot(axis,beam)
    tangent=cross(beam,axis)
    n=int(H/C)
    bands=[]
    for f in product(range(-n,n+1),repeat=3):
        q=dot(f,f)
        if f<=(0,0,0) or not allowed(f) or C*C*q>H*H:
            continue
        offset=a*dot(axis,f)
        initial=dot(beam,f)
        bands.append((q,initial,2*dot(tangent,f),2*offset-initial))
    candidates=None
    for t in points:
        vals=set()
        for q,b,s,d in bands:
            proj=abs(b+t*(s+t*d))
            if proj:
                e=q*(1+t*t)/proj
                if L*L<=C*C*m*e*e<=H*H:
                    vals.add(e)
        candidates=vals if candidates is None else candidates & vals
    if not complete:
        return sorted(candidates)
    def predicts_extra(e):
        for q,b,s,d in bands:
            for level in (q/e,-q/e):
                poly=(b-level,s,d-level)
                if has_root(poly,lo,hi) and extra_root(poly,points,lo,hi):
                    return True
        return False
    return sorted(e for e in candidates if not predicts_extra(e))
