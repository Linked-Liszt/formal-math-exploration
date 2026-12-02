"""Bounded search for flips of monic height-two signed Laurent polynomials.

One polynomial and a depth-first stack at a time. Only nontrivial hits printed.
"""

import itertools, sys
from collections import Counter
from signed_rows import unequal, bounds


def delta(row, older, u, v, d):
    c = Counter()
    for factor, (lo, hi), sign in ((u, row[1], 1), (v, row[0], -1)):
        for j, k in factor.items():
            for t in range(j + lo, j + hi + 1):
                c[t] += sign * k
    if older:
        for (lo, hi), sign in zip(older, (-1, 1)):
            for x in range(lo + d, hi + d + 1):
                c[x] += sign
    return {x: k for x, k in c.items() if k}


def prefix(u, d, m, H, budget, counts):
    v = {d - j: k for j, k in u.items()}
    nodes = 0

    def visit(rows):
        nonlocal nodes
        nodes += 1
        j = len(rows)
        prev = rows[-1]
        diff = delta(prev, rows[-2] if j >= 2 else None, u, v, d)
        if not diff and prev[0] == prev[1]:
            counts["completed"] += 1
            t = prev[0][1]  # first A interval starts at 0, last B ends at t
            if any(
                (t - hi, t - lo) != b
                for ((lo, hi), _), (_, b) in zip(rows, reversed(rows))
            ):
                counts["nontrivial"] += 1
                print((d, u, rows), flush=True)
        if j >= H + 1 or nodes >= budget:
            return
        if j >= 2:
            amin, amax = bounds(rows, 0)
            bmin, bmax = bounds(rows, 1)
        if diff:
            cand = unequal(diff)
        elif j >= 2:
            lo = max(amin, bmin)
            hi = min(amax, bmax)
            cand = (
                ((l, r), (l, r)) for l in range(lo, hi + 1) for r in range(l, hi + 1)
            )
        else:
            raise ValueError("self-reciprocal factor in search")
        for a, b in cand:
            if j >= 2 and (a[0] < amin or a[1] > amax or b[0] < bmin or b[1] > bmax):
                continue
            if nodes >= budget:
                return
            visit(rows + [(a, b)])

    visit([((0, m - 1), (0, m - 1))])
    counts["starts"] += 1
    counts["nodes"] += nodes
    if nodes >= budget:
        counts["node_limit_starts"] += 1


if __name__ == "__main__":
    R, M, H, budget = map(int, sys.argv[1:])
    counts = Counter()
    for d in (0, 1):
        # Symmetric range under j -> d-j. Vertex coefficients must be positive.
        js = list(range(-R, d + R + 1))
        for coeff in itertools.product((-1, 0, 1), repeat=len(js)):
            if -1 not in coeff or 1 not in coeff or coeff >= coeff[::-1]:
                continue
            u = {j: k for j, k in zip(js, coeff) if k}
            if (2 * min(u) < d and u[min(u)] < 0) or (2 * max(u) > d and u[max(u)] < 0):
                continue
            counts["kernels"] += 1
            for m in range(1, M + 1):
                prefix(u, d, m, H, budget, counts)
    print(dict(counts), file=sys.stderr)
