"""Certified angular-cell obstruction. Only integer/rational predicates decide coverage.
Usage: python3 tail.py [threshold [anchor step degrees [observer step degrees]]].
Floating trig proposes grid rays only. All spacing, order and endpoints are checked.
"""

from fractions import Fraction as F
from math import sin, cos, radians, ceil
from itertools import product
import sys
import numpy as np

N = int(sys.argv[1]) if len(sys.argv) > 1 else 226
astep = F(sys.argv[2]) if len(sys.argv) > 2 else F("0.84")
ostep = F(sys.argv[3]) if len(sys.argv) > 3 else F("0.4")
# Use explicit rational lower and upper bounds for pi.
pi_lo, pi_hi = F(31415926, 10**7), F(31415927, 10**7)
eps = F(1, 10**7)


def rays(step, count, start=0):
    result = []
    for j in range(count):
        angle = radians(float(start + j * step))
        result.append((round(10**9 * sin(angle)), round(10**9 * cos(angle))))
    gap = step * pi_lo / 180 - eps
    for (a, b), (c, d) in zip(result, result[1:]):
        assert a * c + b * d > 0
        t = F(b * c - a * d, a * c + b * d)
        assert 0 < t < 1 and t - t**3 / 3 > gap - F(1, 10000)
        # Alternating arctan series gives tighter certified lower bound.
        assert t - t**3 / 3 + t**5 / 5 - t**7 / 7 > gap
    return result, gap


def polygon(n):
    m = n**6
    k = (n - 3) // 2

    def point(j, s):
        return (-16 * m * j, s * (4 * m * m + 5 * m * j - j * j))

    unit = 4 * m * m
    return (
        [(-4 * unit, -2 * unit)]
        + [point(j, -1) for j in reversed(range(k))]
        + [(3 * unit, 0)]
        + [point(j, 1) for j in range(n - 3 - k)]
        + [(-4 * unit, 2 * unit)]
    )


def hull(points):
    p = sorted(points)

    def chain(q):
        h = []
        for x, y in q:
            while len(h) >= 2:
                (a, b), (c, d) = h[-2:]
                if (c - a) * (y - b) > (d - b) * (x - a):
                    break
                h.pop()
            h.append((x, y))
        return h[:-1]

    return chain(p) + chain(p[::-1])


def grid():
    # 0.1 degrees keeps both anchor distances above .003; checked below.
    dirs, width = rays(astep, ceil(110 / astep), F(1, 10))
    assert dirs[0][1] > 0
    assert all(s > 0 and 4 * 10**6 * s * s > 9 * (s * s + c * c) for s, c in dirs)
    # Each anchor shift <5/n^5. Direction error <= 2*(5/n^5)/.003.
    assert N >= 10 and F(5, N**5) * 1000 / 3 < F(1, 2)
    budget = pi_hi / 2 + F(10000, 3 * N**4)
    cap = int(budget / width)

    def count(s, c):
        return sum(a * c < b * s for a, b in dirs) - 1

    r, small, big = map(lambda v: count(*v), [(3, 1), (4, 3), (4, -1)])
    assert max(r, big) < 128
    rows = []  # side, row at A, number of column bins at B
    for side, k in [(1, r), (-1, big)]:
        for i in range(k):
            rows.append((side, i, r if side == 1 else big if i < small else small))
    return dirs, rows, r, cap


def observer_windows(ox, oy, dirs, rows, step):
    # Integer vectors from downward vertical to upward vertical, right half-plane.
    assert (180 / step).denominator == 1
    obs, gap = rays(step, int(180 / step) + 1)
    assert obs[0] == (0, 10**9) and obs[-1] == (0, -(10**9))
    assert all(s > 0 for s, c in obs[1:-1])
    span = ceil(pi_hi / N / gap) + 1

    # For each corner find a closed containing observer bin by binary search.
    def bin_at(side, i, j):
        s, c = dirs[i]
        S, C = dirs[j]
        z = c * S + s * C
        assert z > 0
        dx = side * 2 * s * S - ox * z
        dy = c * S - s * C - oy * z
        if ox > 0:
            dx = -dx
        assert dx > 0
        lo, hi = 0, len(obs) - 1
        while hi - lo > 1:
            mid = (lo + hi) // 2
            a, b = obs[mid]
            if b * dx + a * dy >= 0:
                lo = mid
            else:
                hi = mid
        return lo

    options = [[0] * len(rows) for _ in obs]
    for row, (side, i, cols) in enumerate(rows):
        for j in range(cols):
            bins = [bin_at(side, i + p, j + q) for p, q in product(range(2), repeat=2)]
            # Starting bin contains first hit direction. Relative to that bin's
            # left edge, advancing span full bins already passes the last hit.
            for start in range(max(0, min(bins) - span + 1), max(bins) + 1):
                options[start][row] |= 1 << j

    def transpose(m):
        out = [0] * len(rows)
        for i, (side, _, cols) in enumerate(rows):
            offset = (
                0
                if side == 1
                else next(j for j, row in enumerate(rows) if row[0] == -1)
            )
            for j in range(cols):
                if m[i] & (1 << j):
                    out[offset + j] |= 1 << (i - offset)
        return out

    unique = sorted(set(tuple(m) for m in options))
    return limbs([list(m) + transpose(m) for m in unique])


def feasible(rows, a, b):
    """Bipartite cover with at most a rows and b columns."""
    while True:
        optional = [m for m in rows if 0 < m.bit_count() <= b]
        a -= sum(m.bit_count() > b for m in rows)
        if a < 0:
            return False
        if len(optional) <= a:
            return True
        if not b:
            return False
        cols = {}
        for j, m in enumerate(optional):
            while m:
                v = m & -m
                cols[v] = cols.get(v, 0) | (1 << j)
                m -= v
        needed = sum(key for key, mask in cols.items() if mask.bit_count() > a)
        if not needed:
            break
        b -= needed.bit_count()
        if b < 0:
            return False
        rows = [m & ~needed for m in optional]
    if len(cols) <= b:
        return True
    k = max(range(len(optional)), key=lambda i: optional[i].bit_count())
    selected = optional.pop(k)
    return feasible(optional, a - 1, b) or feasible(
        [m & ~selected for m in optional], a, b - selected.bit_count()
    )


def limbs(values):
    mask = (1 << 64) - 1
    return np.array(
        [[m & mask for m in row] + [m >> 64 for m in row] for row in values],
        dtype=np.uint64,
    )


def sweep():
    dirs, rows, r, cap = grid()
    allcols = limbs([[(1 << cols) - 1 for _, _, cols in rows] * 2])[0]
    W = [
        observer_windows(x, y, dirs, rows, ostep)
        for x, y in [(3, 0), (-4, -2), (-4, 2)]
    ]
    print("options", list(map(len, W)), "cap", cap, "right rows", r, flush=True)
    # Vectorize over both left observers. Degree = number of B bins forced
    # if A leaves any ray of this row bin uncovered.
    pair = W[1][:, None, :] | W[2][None, :, :]
    for ri, window in enumerate(W[0]):
        counts = np.bitwise_count(allcols & ~(pair | window))
        half = counts.shape[2] // 2
        degrees = counts[:, :, :half] + counts[:, :, half:]
        D = len(rows)
        dr = np.sort(degrees[:, :, D : D + r], axis=2)[:, :, ::-1]
        dl = np.sort(degrees[:, :, D + r :], axis=2)[:, :, ::-1]
        for right in range(min(r, cap) + 1):
            fr = (degrees[:, :, :r] > right).sum(axis=2)
            fl = (degrees[:, :, r:D] > cap - right).sum(axis=2)
            if right < r:
                fr = np.maximum(fr, dr[:, :, right])
            if cap - right < D - r:
                fl = np.maximum(fl, dl[:, :, cap - right])
            forced = fr + fl
            if np.any(forced <= cap):
                for u, v in zip(*np.where(forced <= cap)):
                    parts = allcols & ~(pair[u, v] | window)
                    masks = [
                        int(x) + (int(y) << 64)
                        for x, y in zip(parts[:D], parts[half : half + D])
                    ]
                    for a in range(int(fr[u, v]), min(r, cap - int(fl[u, v])) + 1):
                        if feasible(masks[:r], a, right) and feasible(
                            masks[r:], cap - a, cap - right
                        ):
                            print("relaxation survives", ri, u, v, a, right)
                            return False
    return True


if __name__ == "__main__":
    for n in sorted({N, 720, 721, 1024, 2027}):
        p = polygon(n)
        assert len(p) == n and hull(p) == p
    # Independent brute-force control on every three-by-three bipartite graph.
    from itertools import combinations

    for graph in product(range(8), repeat=3):
        for a, b in product(range(4), repeat=2):
            direct = any(
                (
                    sum(
                        1 << j
                        for j in range(3)
                        if any(graph[i] & (1 << j) for i in kept)
                    )
                ).bit_count()
                <= b
                for kept in combinations(range(3), 3 - a)
            )
            assert feasible(list(graph), a, b) == direct
    success = sweep()
    print("uniform exclusion", success)
    sys.exit(0 if success else 1)
