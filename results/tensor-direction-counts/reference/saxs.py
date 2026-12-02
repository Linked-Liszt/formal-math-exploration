"""Unoriented angular planes. Beam and frequency coordinates may be exact real algebraic numbers. Cone format (axis,cos² beta).
Degrees and exponents are integers. Beam, frequency and cone parameters are exact real algebraic numbers.
"""

import math
import mpmath as mp
import sympy as s
from .texture import degree
from .scalars import scalar, integer

X = s.symbols("x y z", real=True)
T = s.Symbol("t", real=True)


def _vec(v):
    if len(v) != 3:
        raise ValueError("three coordinates required")
    values = [scalar(i, "direction coordinate") for i in v]
    if any(x.is_real is not True or x.is_algebraic is not True or x.has(s.Float)
           for x in values):
        raise ValueError("expected exact real algebraic coordinates")
    pivot = next((x for x in values if x != 0), s.Integer(1))
    return s.Matrix([scalar(x / pivot) for x in values])


def _plane(v):
    if all(scalar(x)==0 for x in v):
        raise ValueError("zero normal")
    e = s.eye(3)[
        :, next(i for i in range(3) if any(scalar(x)!=0 for x in v.cross(s.eye(3)[:, i])))
    ]
    p = v.cross(e)
    return p, v.cross(p)


def mono(d):
    d = integer(d, "d")
    for i in range(d + 1):
        for j in range(d + 1 - i):
            yield (i, j, d - i - j)


def monval(v, p):
    return _monval(tuple(scalar(x, "coordinate") for x in v),
                   tuple(integer(i, "exponent") for i in p))


def _monval(v, p):
    return math.prod(x**i for x, i in zip(v, p))


def _number(x):
    return mp.mpf(str(s.N(x, mp.mp.dps + 10)))


def _condition(build):
    # For a known full-column-rank matrix, resolve its smallest singular
    # value well above the working absolute roundoff before taking the ratio.
    digits = 70
    while True:
        with mp.workdps(digits):
            values = mp.svd(build(), compute_uv=False)
            if values[len(values)-1] > values[0] * mp.power(10, 25-digits):
                return values[0] / values[len(values)-1]
        digits *= 2


def _generic_condition(beams, L):
    # Finite, explicitly chosen projective samples on each circle. Domain has
    # symmetric tensor Frobenius norm. Ordinary Euclidean sample norm.
    def samples():
        rows = []
        for b in beams:
            b = _vec(b)
            p, q = _plane(b)
            for t in range(L + 1):
                v = p + t * q
                u = [_number(x) / mp.sqrt(_number(v.dot(v))) for x in v]
                rows.append(
                    [
                        _monval(u, m)
                        * mp.sqrt(
                            math.factorial(L)
                            / mp.mpf(math.prod(math.factorial(e) for e in m))
                        )
                        for m in mono(L)
                    ]
                )
        return mp.matrix(rows)
    return _condition(samples)


def saxs(L, k, beams=(), cones=()):
    """Direct rank at k. hidden basis represented by one common factor and
    exponent triples multiplying it. kappa at nonzero k uses weighted meridians.
    For a continuum of eligible beams we choose a finite full-rank subdesign.
    """
    L=integer(L,"degree")
    degree(L)
    k = _vec(k)
    fixed = []
    for v in beams:
        b = _vec(v)
        if b.is_zero_matrix:
            raise ValueError("zero beam")
        if scalar(k.dot(b)) == 0:
            fixed.append(b)
    rings = []
    for axis, c in cones:
        a = _vec(axis)
        c = scalar(c, "cone cosine squared")
        if a.is_zero_matrix or c.is_real is not True or not 0 <= c < 1:
            raise ValueError("nonzero axis and 0 <= cos²(beta) < 1 required")
        rings.append((a, c))
    if k.is_zero_matrix:
        if rings:
            a, c = rings[0]
            p, q = _plane(a)

            def unit(v):
                return v / s.sqrt(v.dot(v))

            # Distinct azimuths in a half-open half-circle.
            fixed = [
                s.sqrt(c) * unit(a)
                + s.sqrt(1 - c)
                * ((1 - t * t) * unit(p) + 2 * t * unit(q))
                / (1 + t * t)
                for t in map(s.Integer, range(L + 1))
            ]
        unique = []
        for b in fixed:
            if all(any(scalar(x) != 0 for x in b.cross(u)) for u in unique):
                unique.append(b)
        fixed = unique
    else:
        p, q = _plane(k)
        v = p + T * q
        infinity = False
        polys = []
        for b in fixed:
            expr = s.Poly(k.dot(v.cross(b)), T, extension=True)
            polys.append(expr)
            infinity |= scalar(k.dot(q.cross(b))) == 0
        for a, c in rings:
            expr = s.Poly(a.dot(v) ** 2 - c * a.dot(a) * v.dot(v), T, extension=True)
            if expr.is_zero:
                return dict(
                    rank=math.comb(L + 2, 2),
                    factor=1,
                    multipliers=[],
                    kappa=mp.mpf(1),
                    count=math.inf,
                )
            infinity |= scalar(a.dot(q) ** 2 - c * a.dot(a) * q.dot(q)) == 0
            polys.append(expr)
        # Factor over Q first: repeated and shared roots must count only once.
        if any(not poly.domain.is_ZZ and not poly.domain.is_QQ for poly in polys):
            # The restrictions are linear or quadratic, including at irrational
            # tangencies. Remove repeated algebraic roots exactly.
            roots = []
            for poly in polys:
                for root in poly.real_roots():
                    if all(scalar(root-other) != 0 for other in roots):
                        roots.append(root)
        else:
            factors = {f.monic() for poly in polys for f, _ in poly.factor_list()[1]}
            roots = [r for f in sorted(factors, key=str) for r in f.real_roots()]
        fixed = [p + t * q for t in roots] + ([q] if infinity else [])
    m = len(fixed)
    multipliers = list(mono(L - m)) if m <= L else []
    rank = math.comb(L + 2, 2) - len(multipliers)
    factor = math.prod(b.dot(s.Matrix(X)) for b in fixed) if multipliers else 1
    if multipliers:
        cond = mp.inf
    elif k.is_zero_matrix:
        cond = _generic_condition(fixed, L)
    else:
        def vandermonde():
            # Rotation of all meridians by pi/2 preserves singular values.
            phases = []
            for b in fixed:
                u = _number(b.dot(p)) / mp.sqrt(_number(p.dot(p)))
                v = _number(b.dot(q)) / mp.sqrt(_number(q.dot(q)))
                phases.append((u + 1j * v) ** 2 / (u * u + v * v))
            return mp.matrix([[z**j for j in range(L + 1)] for z in phases])
        cond = _condition(vandermonde)
    return dict(
        rank=rank,
        factor=factor,
        multipliers=multipliers,
        kappa=cond,
        count=math.inf if k.is_zero_matrix and rings else m,
    )


def ordinary_worst(axes):
    """Minimum number of distinct eligible planes over nonzero frequencies."""
    axes = [_vec(a) for a in axes]

    def key(v):
        if all(scalar(x)==0 for x in v):
            raise ValueError("zero rotation axis")
        return tuple(_vec(v))

    axes = [s.Matrix(a) for a in dict.fromkeys(key(a) for a in axes)]
    from itertools import combinations

    lines = {key(a.cross(b)) for a, b in combinations(axes, 2)}
    # Generic point on each secant; intersections of distinct secants off axes.
    worst = len(axes)
    for n in lines:
        size = sum(scalar(s.Matrix(n).dot(a)) == 0 for a in axes)
        worst = min(worst, len(axes) - size + 1)
    axis_set = {key(a) for a in axes}
    for u, v in combinations(lines, 2):
        k = s.Matrix(u).cross(s.Matrix(v))
        if key(k) not in axis_set:
            worst = min(worst, len({key(a.cross(k)) for a in axes}))
    return worst
