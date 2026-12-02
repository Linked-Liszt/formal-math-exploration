"""Exhaustive sparse-complement catalogue and rational contraction certificates."""

from itertools import combinations, permutations, product, chain
from fractions import Fraction as Q
from pathlib import Path
import json


def canonical(n, edges):
    degree = [sum(i in edge for edge in edges) for i in range(n)]
    # Isolates have no effect on the resulting edge list.
    blocks = [
        [i for i, d in enumerate(degree) if d == k]
        for k in sorted(set(degree) - {0}, reverse=True)
    ]
    keys = []
    for orders in product(*(permutations(b) for b in blocks)):
        labels = {v: i for i, v in enumerate(chain.from_iterable(orders))}
        keys.append(
            tuple(sorted(tuple(sorted((labels[i], labels[j]))) for i, j in edges))
        )
    return min(keys)


def catalogue(n):
    layer = {()}
    for count in range(n - 1):
        yield from sorted(layer)
        if count < n - 2:
            layer = {
                canonical(n, edges + (e,))
                for edges in layer
                for e in combinations(range(n), 2)
                if e not in edges
            }


def bipartite(n, edges):
    return any(
        all(((color >> i) ^ (color >> j)) & 1 for i, j in edges)
        for color in range(1 << n)
    )


def equations(U, edges):
    n, r = len(U), len(U[0])
    rows = [list(u) for u in zip(*U)]
    pairs = [
        (rows[a], rows[b], [(i * r + a, i * r + b) for i in range(n)], int(a == b))
        for a in range(r)
        for b in range(a, r)
    ]
    pairs += [
        (U[i], U[j], [(i * r + a, j * r + a) for a in range(r)], 0) for i, j in edges
    ]
    F, J = [], []
    for u, v, ids, target in pairs:
        F.append(sum(a * b for a, b in zip(u, v)) - target)
        deriv = [0] * (n * r)
        for (i, j), a, b in zip(ids, u, v):
            deriv[i] += b
            deriv[j] += a
        J.append(deriv)
    return F, J


def inverse(A):
    m = len(A)
    T = [list(row) + [Q(i == j) for j in range(m)] for i, row in enumerate(A)]
    for i in range(m):
        j = next(j for j in range(i, m) if T[j][i])
        T[i], T[j] = T[j], T[i]
        T[i] = [v / T[i][i] for v in T[i]]
        for j in range(m):
            if j != i:
                z = T[j][i]
                T[j] = [a - z * b for a, b in zip(T[j], T[i])]
    return [row[m:] for row in T]


def verify(n, E, data):
    raw, cols = data
    U = [[Q(x, 10**14) for x in row] for row in raw]
    r = len(U[0])
    assert len(U) == n and all(len(row) == r for row in U) and 0 < r < n
    F, J = equations(U, E)
    assert len(set(cols)) == len(cols) == len(F)
    B = inverse([[row[i] for i in cols] for row in J])
    norm = max(sum(map(abs, row)) for row in B)
    rho = Q(1, 10**7)
    assert max(abs(sum(a * b for a, b in zip(row, F))) for row in B) < rho / 2
    assert 2 * n * rho * norm < Q(1, 2)
    umax = max(map(abs, chain.from_iterable(U)))
    assert all(
        abs(sum(a * b for a, b in zip(U[i], U[j]))) > r * rho * (2 * umax + rho)
        for i, j in combinations(range(n), 2)
        if (i, j) not in E
    )


def key(n, E):
    return str(n) + ":" + ",".join(str(i) + str(j) for i, j in E)


def main():
    pairs = list(combinations(range(4), 2))
    all_four = {canonical(4, E) for size in range(7) for E in combinations(pairs, size)}
    assert len(all_four) == 11 and {E for E in all_four if len(E) <= 2} == set(
        catalogue(4)
    )
    data = json.loads(Path(__file__).with_name("projectors.json").read_text())
    for n in range(3, 9):
        counts = [0, 0, 0]
        for E in catalogue(n):
            if bipartite(n, E):
                counts[0] += 1
            elif n == 5 and E == ((0, 1), (0, 2), (1, 2)):
                counts[1] += 1
            else:
                verify(n, E, data[key(n, E)])
                counts[2] += 1
        print(
            "order, bipartite, triangle exception, certified:", n, *counts, flush=True
        )


if __name__ == "__main__":
    main()
