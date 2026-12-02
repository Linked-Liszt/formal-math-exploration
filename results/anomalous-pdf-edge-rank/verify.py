"""Offline exact checks. Python 3 standard library, <1 minute, <40 MB."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import comb, sqrt
from random import Random
from time import monotonic


def pairs(n):
    return list(combinations_with_replacement(range(n), 2))


def row(x, y):
    return [(1 if i == j else 2) * (x[i]*x[j] + y[i]*y[j])
            for i, j in pairs(len(x))]


def echelon(rows):
    basis = {}
    for vector in rows:
        v = list(map(F, vector))
        for j, t in enumerate(v):
            if t:
                if j not in basis:
                    basis[j] = [u/t for u in v]
                    break
                v[:] = [u-t*w for u, w in zip(v, basis[j])]
    return basis


def kernel(rows):
    """Basis of unobservable partial vectors, ordered by free upper-triangle column."""
    basis = echelon(rows)
    null = []
    for j in range(len(rows[0])):
        if j in basis:
            continue
        v = [F(0)]*len(rows[0])
        v[j] = F(1)
        for i in sorted(basis, reverse=True):
            v[i] = -sum(a*b for a, b in zip(basis[i][i+1:], v[i+1:]))
        null.append(v)
    return null


def solve(matrix, rhs):
    """Solve a nonsingular square rational system."""
    n = len(rhs)
    augmented = [list(map(F, r))+[F(y)] for r, y in zip(matrix, rhs)]
    basis = echelon(augmented)
    if set(basis) != set(range(n)):
        raise ValueError("Singular system")
    x = [F(0)]*n
    for i in reversed(range(n)):
        x[i] = basis[i][-1] - sum(a*b for a,b in zip(basis[i][i+1:n], x[i+1:]))
    return x


def estimate(rows, target, covariance=None):
    """Return (optimal data weights, exact variance), or None for an ambiguous target.

    Supply upper-triangle rows, a target in the same order, and a calibrated
    symmetric positive-definite rational covariance (default identity).
    """
    pivots = sorted(echelon(rows))
    if len(target) != len(rows[0]):
        raise ValueError("Target dimension differs from the partial count")
    if any(sum(a*b for a,b in zip(target, v)) for v in kernel(rows)):
        return None
    cols = [[F(r[j]) for r in rows] for j in pivots]
    weighted = cols if covariance is None else [solve(covariance, c) for c in cols]
    gram = [[sum(a*b for a,b in zip(v,w)) for w in weighted] for v in cols]
    t = [target[j] for j in pivots]
    beta = solve(gram, t)
    alpha = [sum((b*v[i] for b,v in zip(beta,weighted)), F(0)) for i in range(len(rows))]
    return alpha, sum((a*b for a,b in zip(t,beta)), F(0))


def optimal_design(rows, target, noise, k):
    """Return (settings, time fractions, optimal SD for T=1), or None.

    Enumerates independent supports; intended for a small candidate menu.
    The supplied positive noise entries are per-unit-time SDs.
    """
    if len(noise) != len(rows) or any(s <= 0 for s in noise):
        raise ValueError("Supply one positive per-time SD per setting")
    if not any(target):
        return (), (), F(0)
    best = None
    for size in range(1, min(k, len(echelon(rows)))+1):
        for ix in combinations(range(len(rows)), size):
            subset = [rows[i] for i in ix]
            if len(echelon(subset)) != size:
                continue
            result = estimate(subset, target)
            if result is None:
                continue
            costs = [noise[i]*abs(a) for i,a in zip(ix, result[0])]
            sd = sum(costs)
            if best is None or sd < best[2]:
                best = ix, tuple(c/sd for c in costs), sd
    return best


def det(matrix):
    work = [list(map(F, r)) for r in matrix]
    product = F(1)
    for i in range(len(work)):
        pivot = next((j for j in range(i, len(work)) if work[j][i]), None)
        if pivot is None:
            return F(0)
        if pivot != i:
            work[i], work[pivot] = work[pivot], work[i]
            product = -product
        product *= work[i][i]
        for j in range(i+1, len(work)):
            ratio = work[j][i]/work[i][i]
            work[j] = [a-ratio*b for a,b in zip(work[j], work[i])]
    return product


def rank_tests():
    rng = Random(451)
    for n in range(1, 9):
        N = comb(n+1, 2)
        for d in (1, 2):
            x = [rng.randrange(1, 1000) for _ in range(n)]
            y = [rng.randrange(1, 1000) if d == 2 else 0 for _ in x]
            data = [row(x, y)]
            for s in range(1, n+1):
                for u, v in [(1, 0), (-1, 0)] + ([(0, 1)] if d == 2 else []):
                    xx, yy = x[:], y[:]
                    xx[s-1] += u
                    yy[s-1] += v
                    data.append(row(xx, yy))
                m = n-s
                q = max(0, n-d)
                rank = 1+(d+1)*s if m >= d else N-max(0, comb(q+1, 2)-s)
                assert len(echelon(data)) == rank, (n, d, s)
    # A fourth complex absolute channel, its disappearance for collinear
    # backgrounds, and a circle causing loss even with distinct energies.
    def one_edge(background, points):
        return [row([u]+[x for x, _ in background], [v]+[y for _, y in background])
                for u, v in points]
    points = [(0, 0), (1, 0), (-1, 0), (0, 1)]
    full = one_edge([(1, 0), (0, 1)], points)
    assert len(echelon(full)) == 4
    assert len(echelon([[a-b for a, b in zip(r, full[0])] for r in full])) == 3
    assert len(echelon(one_edge([(1, 2), (2, 4)], points))) == 3
    circle = [(1, 0), (-1, 0), (0, 1), (0, -1)]
    assert len(echelon(one_edge([(1, 0), (0, 1)], circle))) == 3
    # Real four-species eight-energy schedule and basis of its kernel.
    four = []
    for i in range(4):
        for offset in (-1, 1):
            x = [1]*4
            x[i] += offset
            four.append(row(x, [0]*4))
    cycles = [[0, 1, -1, 0, 0, 0, -1, 0, 1, 0],
              [0, 1, 0, -1, 0, -1, 0, 0, 1, 0]]
    assert len(echelon(four)) == 8 and len(echelon(cycles)) == 2
    assert all(sum(a*b for a,b in zip(r,v)) == 0 for r in four for v in cycles)

    assert len(kernel(four)) == 2
    assert estimate(four, cycles[0]) is None
    alpha, var = estimate([[1,0,2],[0,1,0],[1,0,2]], [1,1,2],
                          [[2,0,1],[0,1,0],[1,0,2]])
    assert alpha == [F(1,2),1,F(1,2)] and var == F(5,2)
    assert estimate([[0,0]], [0,0]) == ([0], 0)
    # Separate window-specific real baselines can exceed the common-baseline cap.
    shifted = []
    for i, base in enumerate([[1,2,3,4],[2,1,3,5],[3,1,4,2],[4,3,2,1]]):
        for t in (-1,0,1):
            u = base[:]
            u[i] += t
            shifted.append(row(u,[0]*4))
    assert len(echelon(shifted)) == 10
    # The Lean four-species full-rank instance.
    complex_four = []
    for i, dx, dy in [(0,0,0)]+[(i,x,y) for i in range(3) for x,y in ((1,0),(-1,0),(0,1))]:
        x, y = [1,2,3,4], [1,4,2,3]
        x[i] += dx
        y[i] += dy
        complex_four.append(row(x,y))
    assert len(echelon(complex_four)) == 10 and det(complex_four) == -256000


# Values from the Henke Fe and O .nff tables at shared energy knots, eV.
TABLE = [
    ("6746.54", "23.3481", ".528004", "8.06994", ".0489916"),
    ("6855.65", "23.0124", ".513483", "8.06816", ".0473650"),
    ("6966.54", "22.4591", ".499359", "8.06642", ".0457894"),
    ("7079.22", "20.9344", ".485638", "8.06471", ".0442644"),
]


def examples():
    for name, c, knots in [('FeO', F(1,2), (1,2,3)), ('FeO wider', F(1,2), (0,2,3)),
                            ('Fe2O3', F(2,5), (0,2,3))]:
        W = []
        for i in knots:
            _, a,b,x,y = map(F, TABLE[i])
            W.append(row([c*a,(1-c)*x], [c*b,(1-c)*y]))
        G = [[sum(r[i]*r[j] for r in W) for j in range(3)] for i in range(3)]
        D = det(G)
        assert D == det(W)**2 and D > 0
        variances = [det([[G[i][j] for j in range(3) if j != h]
                          for i in range(3) if i != h])/D for h in range(3)]
        for h, v in enumerate(variances):
            alpha, actual = estimate(W, [int(i==h) for i in range(3)])
            assert actual == v and sum(t*t for t in alpha) == v
        # Certify sigma_min by Sylvester's criterion on G-s^2 I.
        lo, hi = F(0), F(1)
        for _ in range(40):
            mid = (lo+hi)/2
            shifted = [[G[i][j] - (mid**2 if i == j else 0)
                        for j in range(3)] for i in range(3)]
            if all(det([r[:k] for r in shifted[:k]]) > 0 for k in (1,2,3)):
                lo = mid
            else:
                hi = mid
        assert lo > 0 and hi < 1
        print(name, 'SDs', *(round(sqrt(v), 4) for v in variances),
              'worst SD bracket', float(1/hi), float(1/lo))


def design_tests():
    menu = [[1,F(j,2),F(j,2)**2] for j in range(-2,3)]
    assert optimal_design(menu,[0,1,0],[1]*5,2) == ((0,4),(F(1,2),F(1,2)),1)
    assert optimal_design(menu,[0,1,4],[1]*5,2) is None
    assert optimal_design(menu,[0,1,4],[1]*5,3)[2] == 8
    feo = []
    for entry in TABLE:
        _,a,b,x,y = map(F,entry)
        feo.append(row([a/2,x/2], [b/2,y/2]))
    ix, fractions, sd = optimal_design(feo,[0,1,0],[1]*4,3)
    print('FeO cross partial design', ix, [round(float(t),5) for t in fractions],
          'SD for T=1', round(float(sd),5))
    for z in [F(-2), F(-3,4), F(-1,2), F(-1,5), F(0), F(2,5), F(1,2), F(2)]:
        if abs(z) >= F(1,2):
            nodes = [-1, 0, 1]
            w = [z-F(1,2), -2*z, z+F(1,2)]
            dual = lambda u: (1 if z > 0 else -1)*(2*u*u-1)
        else:
            sign = 1 if z >= 0 else -1
            v = 2*z-sign
            h = abs(sign-v)
            nodes = [v, sign]
            w = [-sign/h, sign/h]
            dual = lambda u: sign*(2*((u-v)/h)**2-1)
        assert [sum(b*x**j for b,x in zip(w,nodes)) for j in range(3)] == [0,1,2*z]
        assert all(abs(dual(F(j,100))) <= 1 for j in range(-100,101))
        assert sum(a*dual(x) for x,a in zip(nodes,w)) == sum(map(abs,w))


if __name__ == '__main__':
    start = monotonic()
    rank_tests()
    examples()
    design_tests()
    print('Passed in %.2f s' % (monotonic()-start))
