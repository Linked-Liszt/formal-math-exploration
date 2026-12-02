"""Exact real/integer prefix optima via pair assignments and difference constraints.
Python standard library; depth <= N choose 2, O(N^4) live matrix entries.
"""
from fractions import Fraction as F
from itertools import combinations
from math import ceil, lcm


def assigned_witness(n, r, indices, integer=False):
    # All rational endpoints are integral in units 1/Q. Every simple cycle has
    # at most n arcs. Multiplying by n+1 then subtracting 1 for each strict
    # inequality preserves the sign test for every cycle, including zero ties.
    ends = [(r**i, r**(i+1)) for i in indices]
    q = 1 if integer else lcm(*(v.denominator for edge in ends for v in edge)) * (n+1)
    bins = [(ceil(lo*q), ceil(hi*q)-1) for lo,hi in ends]
    pairs = tuple(combinations(range(n), 2))
    containers = [sum(1 << e for e, (a,b) in enumerate(pairs) if a <= i < j <= b)
                  for i,j in pairs]
    # d[i][j] bounds x[j]-x[i] above. Initially impose strict frame order.
    d = [[0 if i == j else j-i if i > j else None for j in range(n)] for i in range(n)]

    def constrain(d, i, j, bound):
        if d[j][i] is not None and d[j][i]+bound < 0:
            return None
        if d[i][j] is not None and d[i][j] <= bound:
            return d
        copy = [row[:] for row in d]
        for a in range(n):
            if d[a][i] is None:
                continue
            start = d[a][i]+bound
            for b in range(n):
                if d[j][b] is None:
                    continue
                v = start+d[j][b]
                if copy[a][b] is None or v < copy[a][b]:
                    copy[a][b] = v
        return copy

    def search(level, d, used):
        if level < 0:
            # Shortest paths from a super-source joined at weight zero.
            y = [min(v for v in col if v is not None) for col in zip(*d)]
            return tuple(F(v-y[0], q) for v in y)
        lo, hi = bins[level]
        if hi < lo:
            return None
        for e, (i, j) in enumerate(pairs):
            if used >> e & 1:
                continue
            blocked = used | containers[e]
            if len(pairs)-blocked.bit_count() < level:
                continue
            m = constrain(d, i, j, hi)
            if m is not None:
                m = constrain(m, j, i, -lo)
            if m is not None:
                found = search(level-1, m, blocked)
                if found is not None:
                    return found
        return None

    return search(len(bins)-1, d, 0)


def prefix_witness(n, r, k, integer=False):
    return assigned_witness(n, r, range(k), integer)


def check(w, r, k):
    if w is None or any(y <= x for x, y in zip(w, w[1:])):
        return False
    ds = [y-x for x, y in combinations(w, 2)]
    return all(any(r**i <= d < r**(i+1) for d in ds) for i in range(k))


if __name__ == '__main__':
    assert not check((0, 1, 2, 3), F(2), 5)
    assert not check((0, 2), F(2), 1)
    for r in map(F, ('5/4', '7/5', '3/2', '8/5', '13/8', '7/4', '2', '5/2')):
        for integer in (False, True):
            row = []
            for n in range(2, 7):
                for k in range(n*(n-1)//2, -1, -1):
                    w = prefix_witness(n, r, k, integer)
                    if w is not None:
                        assert len(w) == n and check(w, r, k)
                        row.append(k)
                        break
            print(r, 'integer' if integer else 'real', row, flush=True)
