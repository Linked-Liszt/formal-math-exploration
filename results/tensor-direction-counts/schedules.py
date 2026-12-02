"""Exact integer incidence certificates for our full-rotation designs."""

from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, gcd

AXES = [
    (6, -1, -7),
    (8, -2, 0),
    (-6, 7, 8),
    (7, 6, -7),
    (0, -3, 1),
    (-3, 7, 6),
    (6, 3, -2),
    (6, 3, 3),
    (-7, 3, -1),
    (-6, 3, -6),
    (-7, 6, 8),
    (6, -20, -18),
    (20, 14, -13),
    (15, 28, 18),
    (-11, 30, -12),
]
# Integer normals w specify |w.b|=1 on the unit sphere.
W = [
    (-14, -6, 7),
    (9, -11, 15),
    (-1, 4, 0),
    (-10, -14, 12),
    (-10, -6, -7),
    (3, -3, -7),
    (41, 3, 53),
    (59, 48, -20),
]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    x, y, z = a
    p, q, r = b
    return (y * r - z * q, z * p - x * r, x * q - y * p)


def det(a, b, c):
    return dot(a, cross(b, c))


def project(v):
    d = gcd(*v)
    if not d:
        raise ValueError("zero projective vector")
    sign = next(x for x in v if x) > 0
    return tuple((x if sign else -x) // d for x in v)


def ordinary_certificate(axes):
    assert all(det(*t) for t in combinations(axes, 3))
    lines = [
        (cross(axes[i], axes[j]), {i, j}) for i, j in combinations(range(len(axes)), 2)
    ]
    for (a, A), (b, B), (c, C) in combinations(lines, 3):
        assert A & B & C or det(a, b, c)


def oblique_certificate(W):
    """Enclose all common rays by integer boxes, then exclude bad incidences."""
    scale = 10**30
    pts = []
    for i, j in combinations(range(len(W)), 2):
        a, b = W[i], W[j]
        n = cross(a, b)
        D = dot(n, n)
        A, B, C = dot(a, a), dot(b, b), dot(a, b)
        assert min(A, B) > 2 and D > 2 * (A + B)  # disjoint closed axial caps
        for sign in (-1, 1):
            center = [
                Q((B - sign * C) * x + (sign * A - C) * y, D) for x, y in zip(a, b)
            ]
            rad = (1 - dot(center, center)) / D
            assert rad > 0
            # Round sqrt(rad) down with coordinate error < 1/(2*scale).
            precision = 2 * scale * (max(map(abs, n)) + 1)
            root = Q(isqrt(int(rad * precision**2)), precision)
            for side in (-1, 1):
                p = tuple(
                    round((x + side * root * y) * scale) for x, y in zip(center, n)
                )
                # |p - scale*u|_infty <= 1.
                for k, w in enumerate(W):
                    if k not in (i, j):
                        assert abs(dot(w, p)) > scale + sum(map(abs, w)), (
                            i,
                            j,
                            k,
                            dot(w, p) / scale,
                        )
                pts.append(p)
    for a, b, c in combinations(pts, 3):
        assert abs(det(a, b, c)) > 18 * (scale + 1) ** 2
    return len(pts)
