"""Exact 288-case calculation for the five-row argument in WIDTH-FOUR.md.

Only the standard library is needed. Memory use is below 10 MB of matrices.
"""

from fractions import Fraction
from itertools import permutations


def add(u, v, sign=1):
    return tuple(x + sign * y for x, y in zip(u, v))


def scale(k, v):
    return tuple(k * x for x in v)


def nullspace(equations):
    rows = [list(map(Fraction, v)) for v in equations]
    pivots = []
    for j in range(8):
        i = len(pivots)
        k = next((k for k in range(i, len(rows)) if rows[k][j]), None)
        if k is None:
            continue
        rows[i], rows[k] = rows[k], rows[i]
        rows[i] = [x / rows[i][j] for x in rows[i]]
        for k in range(len(rows)):
            if k != i:
                rows[k] = [x - rows[k][j] * y for x, y in zip(rows[k], rows[i])]
        pivots.append(j)
    basis = []
    for f in range(8):
        if f not in pivots:
            v = [Fraction(0)] * 8
            v[f] = Fraction(1)
            for i, p in enumerate(pivots):
                v[p] = -rows[i][f]
            basis.append(v)
    return basis


def positive_possible(basis, required):
    # Only necessary tests are used. Every case surviving them has dimension one.
    rays = set()
    for u in required:
        w = tuple(sum(x * y for x, y in zip(u, v)) for v in basis)
        head = next((abs(x) for x in w if x), None)
        if head is None:
            return False
        ray = tuple(x / head for x in w)
        if scale(-1, ray) in rays:
            return False
        rays.add(ray)
    return True


def check():
    unit = [tuple(int(i == j) for i in range(8)) for j in range(8)]
    m, a, c, b, n, p, q, r = unit
    total = add(m, n)
    gap = add(n, m, -1)
    cases = 0
    survivors = {}
    for sign in (-1, 1):
        u, v = scale(sign, q), scale(sign, add(r, p, -1))
        positive = [m, a, c, b, n, p, r, gap, u, v]
        left = (scale(2, u), scale(2, c), gap, scale(2, total))
        right = (scale(2, v), scale(2, a), scale(2, b), total)
        for perm3 in permutations((p, a, n)):
            eq3 = [add(i, j, -1) for i, j in zip((r, m, b), perm3)]
            for perm2 in permutations(right):
                cases += 1
                eq2 = [add(i, j, -1) for i, j in zip(left, perm2)]
                basis = nullspace(eq3 + eq2)
                if not positive_possible(basis, positive):
                    continue
                assert len(basis) == 1
                values = tuple(x / basis[0][0] for x in basis[0])
                assert all(sum(x * y for x, y in zip(f, values)) > 0 for f in positive)
                lengths = values[:5]
                drift = (0, *values[5:], 0)
                moment = sum(
                    (drift[j + 1] - drift[j]) * lengths[j] * lengths[j + 1]
                    for j in range(4)
                )
                assert moment != 0
                survivors[values] = moment
    assert cases == 288 and len(survivors) == 4
    for v, moment in sorted(survivors.items()):
        print(tuple(map(int, v)), int(moment))
    return survivors


if __name__ == "__main__":
    check()
