"""Exclusion by forced zeros. No convexity assumptions; standard library."""

from itertools import product, combinations
from collections import Counter


def chapter_control():
    # Figure 2.1 doubled to include its fourth (central) lattice source.
    from math import gcd

    polygon = [(70, 70), (120, 60), (168, 84), (140, 140), (84, 168), (60, 120)]
    for x, y in [(0, 0), (420, 0), (0, 420), (105, 105)]:

        def scan(vertices):
            counts = Counter()
            for a, b in vertices:
                u, v = a - x, b - y
                sign = 1 if u > 0 or (u == 0 and v > 0) else -1
                den = sign * gcd(u, v)
                counts[u // den, v // den] += 1
            return counts

        assert scan(polygon[::2]) == scan(polygon[1::2])
    # All other lattice points of the closed polygon can be added to both
    # samples. Removing a subset of extreme vertices preserves lattice convexity.


def search(side):
    pts = list(product(range(side), repeat=2))
    n = len(pts)
    full = (1 << n) - 1
    lines = [[0] * n for _ in pts]
    for i, j in combinations(range(n), 2):
        x, y = pts[i]
        u, v = pts[j]
        mask = sum(
            1 << k
            for k, (a, b) in enumerate(pts)
            if (a - x) * (v - y) == (b - y) * (u - x)
        )
        lines[i][j] = lines[j][i] = mask
    pencils = [set(row) - {0} for row in lines]
    count = Counter()

    def visit(centers, start, allowed):
        if allowed.bit_count() < 14:
            count["size prunes"] += 1
            return
        if len(centers) == 7:
            count["peels"] += 1
            while True:
                old = allowed
                for c in centers:
                    for mask in pencils[c]:
                        v = mask & allowed
                        if v.bit_count() == 1:
                            allowed ^= v
                if allowed.bit_count() < 14:
                    return
                if old == allowed:
                    raise AssertionError((centers, allowed))
        else:
            for c in range(start, n - (6 - len(centers))):
                if len(centers) >= 2 and not (allowed >> c) & 1:
                    continue
                remaining = allowed
                for k in centers:
                    remaining &= ~lines[k][c]
                visit(centers + [c], c + 1, remaining)

    visit([], 0, full)
    print(side, dict(count), flush=True)


if __name__ == "__main__":
    chapter_control()
    for side in (6, 7):
        search(side)
