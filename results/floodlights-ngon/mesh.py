"""Exact angular-area bounds for every n >= N. Python 3, standard library."""

from functools import cmp_to_key
from fractions import Fraction as F
from math import isqrt

N = 720
MICRO = 10**6
MIN_GAP, MAX_GAP = 1499, 1501  # microradians
BUDGET = 1571500  # upper bound per cluster, microradians


def directions(end):
    """(sine,cosine) up to a common positive scale; all rounding is integer."""
    s, c = 10**8, 64 * 10**8
    out = []
    while s * end[1] < c * end[0]:
        out.append((s, c))
        S, C = 2000 * s + 3 * c, 2000 * c - 3 * s
        norm = isqrt(S * S + C * C)
        s, c = S * 10**9 // norm, C * 10**9 // norm
    for (s, c), (S, C) in zip(out, out[1:]):
        assert s > 0 and S > 0 and S * c > C * s and S * s + C * c > 0
        t = F(S * c - C * s, S * s + C * c)
        assert 0 < t and MIN_GAP < MICRO * (t - t**3 / 3) and MICRO * t < MAX_GAP
    return out


def observer_cap(nodes, rows, cols, ox, oy, tan_max):
    """Maximum number of angular cells a sector can touch at this observer."""
    slopes = []
    for x, y, z in nodes:
        dx, dy = x - ox * z, y - oy * z
        if ox > 0:
            dx = -dx  # fixed reflection, puts all directions in the right half-plane
        assert dx > 0
        slopes.append((dy, dx))

    def compare(i, j):
        a, b = slopes[i]
        c, d = slopes[j]
        diff = a * d - b * c
        return (diff > 0) - (diff < 0)

    order = sorted(range(len(nodes)), key=cmp_to_key(compare))
    rank = [0] * len(nodes)
    for i, j in enumerate(order):
        rank[j] = i
    starts = [0] * len(nodes)
    ends = [0] * len(nodes)
    for i in range(rows - 1):
        for j in range(cols - 1):
            k = i * cols + j
            four = (rank[k], rank[k + 1], rank[k + cols], rank[k + cols + 1])
            starts[min(four)] += 1
            ends[max(four)] += 1
    best = active = right = 0
    num, den = tan_max.numerator, tan_max.denominator
    for left, idx in enumerate(order):
        a, b = slopes[idx]
        while right < len(order):
            c, d = slopes[order[right]]
            dot = a * c + b * d
            if dot <= 0 or den * (c * b - a * d) > num * dot:
                break
            active += starts[right]
            right += 1
        best = max(best, active)
        active -= ends[left]
    return best


def rectangle(u, v, side, tan_max):
    nodes = []
    for s, c in u:
        for S, C in v:
            z = s * C + c * S
            assert z > 0
            nodes.append((side * 2 * s * S, c * S - s * C, z))
    caps = [
        observer_cap(nodes, len(u), len(v), x, y, tan_max)
        for x, y in [(3, 0), (-4, -2), (-4, 2)]
    ]
    return sum(caps) * MAX_GAP**2, caps


def check():
    # delta_j <= 5/n^5 using t=j/n^6. Trimmed distances exceed 0.03.
    assert F(22, 14) + F(334, N**4) < F(BUDGET, MICRO)
    angle = F(22, 7 * N)
    tan_max = angle / (1 - angle**2 / 2)
    right, small, big = [directions(d) for d in [(3, 1), (4, 3), (4, -1)]]
    R, S, B = [(len(d) - 1) * MIN_GAP for d in (right, small, big)]
    cr, rr = rectangle(right, right, 1, tan_max)
    cl, ll = rectangle(small, big, -1, tan_max)
    # x,y are the amounts the anchors spend on the right. Symmetry permits y<=x.
    # Each interval is relaxed in the direction most favorable to coverage.
    step = 500  # microradians
    for x in range(0, BUDGET + 1, step):
        for y in range(0, x + 1, step):
            if max(0, R - x - step) * max(0, R - y - step) > cr:
                continue
            if max(0, S - BUDGET + x) * max(0, B - BUDGET + y) > cl:
                continue
            if max(0, S - BUDGET + y) * max(0, B - BUDGET + x) > cl:
                continue
            raise AssertionError(("budget box not excluded", x, y))
    print("n >=", N, "nodes per angular axis:", *[len(d) for d in (right, small, big)])
    print("isolated-light cell caps, right and left:", rr, ll)


if __name__ == "__main__":
    check()
