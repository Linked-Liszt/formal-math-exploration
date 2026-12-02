"""Exact four-node certificate. Python 3 + SymPy. About 2.3 s and 54 MB locally."""

from collections import Counter
from math import prod
import sympy as sp

S = 1 << 30


class I:
    """Closed interval with integer endpoints in units of 1/S."""

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    def __add__(self, other):
        return I(self.lo + other.lo, self.hi + other.hi)

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        vals = [a * b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return I(min(vals) // S, -(-max(vals) // S))

    def mag(self):
        return I(max(0, self.lo, -self.hi), max(self.hi, -self.lo))

    def sq(self):
        u = self.mag()
        return u * u

    def posdiv(self, other):
        assert self.lo >= 0 and other.lo > 0
        return I(self.lo * S // other.hi, -(-self.hi * S // other.lo))


def const(n):
    return I(n * S, n * S)


one, two, four = map(const, (1, 2, 4))


def cube(x):
    return x * x * x


def root_bounds(x):
    """For nonnegative fixed-point integers, floor and ceil cube roots."""
    v, _ = sp.integer_nthroot(x * S * S, 3)
    v = int(v)
    assert v**3 <= x * S * S < (v + 1) ** 3
    return v, v + int(v**3 != x * S * S)


def symmetric_comparison(a, b):
    # B^3 = 2-a^3. Valid ordered points satisfy a < B, b <= B.
    v = two - cube(a)
    if v.lo <= 0:
        return False
    B = I(root_bounds(v.lo)[0], root_bounds(v.hi)[1])
    den = B.sq() - a.sq()
    if den.lo <= 0:
        return False
    C = one + a
    L = (C * (one + a.sq())).posdiv(den)
    r = C + L
    A = L * (one + (two * b).posdiv(B))
    E = r + L * (two * a).posdiv(B)
    return (A * E - (one + r).sq()).lo > 0


def classify(box):
    a, b, m, k = box
    if a.lo >= b.hi or (k - m).mag().lo >= (b - a).hi:
        return "order"
    x = [m - b, k - a, k + a, m + b]
    norm = sum((cube(u.mag()) for u in x), const(0))
    if norm.lo > four.hi or norm.hi < four.lo:
        return "scale"
    if symmetric_comparison(a, b):
        return "comparison"
    for j in (1, 2, 0, 3):
        u, v, w = x[:j] + x[j + 1 :]
        num = (
            one + (u + v + w).mag() + (u * v + u * w + v * w).mag() + (u * v * w).mag()
        )
        den = prod(((x[j] - t).mag() for t in (u, v, w)), start=one)
        if 4 * num.lo * 125 > 1472 * den.hi:  # 11.776
            return "row"
    return None


def cover():
    # Reflection permits m >= 0. All normalized nodes have |x| < 2.
    extent = I(0, 2 * S)
    stack = [(extent, extent, extent, I(-2 * S, 2 * S))]
    counts = Counter()
    while stack:
        box = stack.pop()
        reason = classify(box)
        if reason:
            counts[reason] += 1
            continue
        i = max(range(4), key=lambda j: box[j].hi - box[j].lo)
        t = box[i]
        mid = (t.lo + t.hi) // 2
        assert t.lo < mid < t.hi, ("unresolved", box)
        for piece in (I(t.lo, mid), I(mid, t.hi)):
            stack.append(box[:i] + (piece,) + box[i + 1 :])
    print("Terminal boxes", dict(counts))


def primitive(expr, var):
    p = sp.Poly(expr, var).clear_denoms(convert=True)[1].primitive()[1]
    return p if p.LC() > 0 else -p


def algebra():
    a, b, t = sp.symbols("a b t")
    P = a**3 + b**3 - 2
    N = 2 * (1 + a) * (1 + b**2)
    D = a * (b**2 - a**2)

    def partial(x):
        return sp.diff(N, x) * D - N * sp.diff(D, x)

    h = sp.rem(sp.expand((b * b * partial(a) - a * a * partial(b)) / 2), P, b)
    assert (
        sp.expand(
            h
            - (
                (2 * a**3 + 3 * a**2) * b**2
                + (-(a**5) + 2 * a**4 + 7 * a**3 + 6 * a**2 - 2) * b
                - (2 - a**3) ** 2
            )
        )
        == 0
    )
    A = primitive(sp.exquo(sp.resultant(P, h, b), a**3 - 2), a)
    B = primitive(sp.exquo(sp.resultant(P, h, a), b**3), b)
    # In Q[a]/(A), represent b via a linear Groebner basis element.
    g = sp.groebner([P, h, A.as_expr()], b, a, domain=sp.QQ).polys[0].as_expr()
    assert sp.degree(g, b) == 1 and g.coeff(b) == 1
    brep = -g.subs(b, 0)

    def reduce_b(expr):
        return sp.rem(expr.subs(b, brep), A.as_expr(), a)

    assert reduce_b(P) == reduce_b(h) == 0
    n, d = reduce_b(N), reduce_b(D)
    assert sp.gcd(d, A.as_expr()) == 1
    K = primitive(sp.resultant(A.as_expr(), t * d - n, a), t)
    for poly, interval in [
        (A, ("0.5552395907", "0.5552395909")),
        (B, ("1.2228992743", "1.2228992745")),
        (K, ("11.7755336772", "11.7755336774")),
    ]:
        assert poly.degree() == 13 and poly.is_irreducible
        assert poly.count_roots(-sp.oo, sp.oo) == 1
        assert poly.count_roots(*map(sp.Rational, interval)) == 1
        print(poly.as_expr(), "unique real zero in", interval)
    assert sp.Rational("11.7755336774") < sp.Rational(1472, 125)


def small_checks():
    # Independent matrix inversion checks, including zero and mixed signs.
    for nodes in ((-2, -1, 1, 2), (-3, 0, 1, 4), (0, 1, 2, 3), (-4, -2, -1, 3)):
        V = sp.Matrix([[sp.Integer(t) ** i for t in nodes] for i in range(4)])
        inverse = V.inv()
        bounds = []
        for j in range(4):
            u, v, w = nodes[:j] + nodes[j + 1 :]
            denominator = abs(prod(nodes[j] - t for t in (u, v, w)))
            numerator = 1 + abs(u + v + w) + abs(u * v + u * w + v * w) + abs(u * v * w)
            assert sp.Rational(numerator, denominator) == sum(map(abs, inverse.row(j)))
            bounds.append(sp.Rational(prod(1 + abs(t) for t in (u, v, w)), denominator))
        if nodes == (-2, -1, 1, 2):
            assert inverse.norm(sp.oo) == sp.Rational(5, 3) < max(bounds)
    print("Explicit inverses checked")


if __name__ == "__main__":
    small_checks()
    algebra()
    cover()
