"""Exact checks use the standard library (<10 MB working data). Optional SVD tests need NumPy."""
from fractions import Fraction
from itertools import combinations
from random import Random


def rank(rows):
    pivots = {}
    for row in rows:
        row = list(map(Fraction, row))
        for i in range(len(row)):
            x = row[i]
            if not x:
                continue
            if i not in pivots:
                pivots[i] = [a / x for a in row]
                break
            row = [a - x*b for a, b in zip(row, pivots[i])]
    return len(pivots)


def components_dimension(spots):
    basis = []
    for h in spots:
        if rank(basis + [h]) > len(basis):
            basis.append(h)
    groups = [{i} for i in range(len(basis))]
    for h in spots:
        support = {i for i in range(len(basis))
                   if rank(basis[:i] + basis[i+1:] + [h]) == len(basis)}
        touched = [g for g in groups if g & support]
        if touched:
            groups = [g for g in groups if g not in touched] + [set.union(*touched)]
    return len(groups) + 3*(3-len(basis))


def dimension(spots, deformation):
    equations = []
    for h in spots:
        u = [sum(a*b for a, b in zip(row, h)) for row in deformation]
        for i, j in combinations(range(3), 2):
            equations.append([((p == i)*u[j] - (p == j)*u[i])*x
                              for p in range(3) for x in h])
    return 9-rank(equations)


def main():
    rng = Random(604)
    axes = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    plane = axes[:2] + [(1, 2, 0), (-3, 1, 0)]
    cases = [([], 9), (axes[:1], 7), (axes[:2], 5), (axes, 3), (plane, 4),
             (plane + [axes[2], (0, 0, -4)], 2), (axes + [(1, 1, 1)], 1),
             (axes + [(1, 1, 0), (1, 0, 1)], 1)]
    for trial in range(600):
        pool = [axes, plane, plane + [axes[2]], axes + [(1, 1, 0), (1, 0, 1)],
                [tuple(rng.randint(-4, 4) for _ in range(3)) for _ in range(8)]][trial % 5]
        spots = [tuple(c*x for x in rng.choice(pool))
                 for c in rng.choices([-3, -1, 1, 2], k=rng.randrange(10))]
        cases.append((spots, None))
    for spots, expected in cases:
        while True:
            a = [[rng.randrange(-4, 5) for _ in range(3)] for _ in range(3)]
            if rank(a) == 3:
                break
        d = dimension(spots, a)
        assert expected is None or d == expected
        assert d == components_dimension(spots)
        frame = any(all(rank(t) == 3 for t in combinations(q, 3))
                    for q in combinations(spots, 4))
        assert frame == (d == 1)
    print(f'{len(cases)} exact dimension and frame checks passed')


def conditioning_tests():
    import numpy as np

    rng = np.random.default_rng(604)
    ratios = []
    for trial in range(240):
        p = rng.normal(size=(3, 4))
        if trial % 3 == 0:
            p = np.column_stack((np.eye(3), [1, 1, 10.0**(-(trial % 5))]))
        p /= np.linalg.norm(p, axis=0)
        deformation = rng.normal(size=(3, 3))
        if trial % 3 == 1:
            deformation = np.diag([1.0, 0.1, 0.001])
        q = deformation @ p
        q /= np.linalg.norm(q, axis=0)
        residual = np.vstack([np.kron(np.eye(3)-np.outer(v, v), u)
                              for u, v in zip(p.T, q.T)])
        positive_min = np.linalg.svd(residual, compute_uv=False)[-2]
        triples = list(combinations(range(4), 3))
        delta = min(abs(np.linalg.det(p[:, t])) for t in triples)
        eps = min(abs(np.linalg.det(q[:, t])) for t in triples)
        kp, kq = 3**0.5/delta, 3**0.5/eps
        bound = 1/(kp*(1 + kq*np.hypot(1, kp)/delta))
        assert 0 < bound <= positive_min*(1+1e-10)
        ratios.append(positive_min/bound)
    print(f'{len(ratios)} SVD checks passed; observed/bound ranged '
          f'from {min(ratios):.4g} to {max(ratios):.4g}')


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--conditioning', action='store_true', help='also run NumPy SVD tests')
    args = parser.parse_args()
    main()
    if args.conditioning:
        conditioning_tests()
