"""Signed height-two search with unequal bottom and top rows.

Small interval search, streaming hits; no dependency outside standard library.
"""

from collections import Counter
from itertools import product
import sys
from signed_rows import bounds
from width_one import stamp, clean, interval


def row(l, n):
    return {x: 1 for x in range(l, l + n)}


def conv(a, b):
    c = Counter()
    for i, x in a.items():
        for j, y in b.items():
            c[i + j] += x * y
    return c


def rev(a, v):
    return {v - x: k for x, k in a.items()}


def quotient(a, den):
    a = clean(a)
    out = {}
    if not a:
        return out
    stop = max(a) - max(den)
    while a:
        p = min(a)
        if p > stop:
            return None
        k = a[p]
        out[p] = k
        for i, z in den.items():
            a[p + i] = a.get(p + i, 0) - k * z
            if not a[p + i]:
                del a[p + i]
    return out


def middle(m, n, t, i, j):
    f, h = row(0, m), row(0, n)
    d = conv(h, row(i[0], i[1] - i[0] + 1))
    d.subtract(conv(f, row(j[0], j[1] - j[0] + 1)))
    # [n]D+[m]rev(D) = [n-m][n+m]U
    num = conv(h, d)
    num.update(conv(f, rev(d, t + 2 * n - 2)))
    return quotient(num, conv(row(0, n - m), row(0, n + m)))


def kernel_diff(v):
    c = Counter(v)
    for i, k in v.items():
        c[i + 1] -= k
    return clean(c)


def offset(c, t, sg):
    return {p + t: k * sg for p, k in c.items()}


def solve(m, n, t, i, j, u, W, H, stats):
    v = rev(u, t + n - 1)
    du = kernel_diff(u)
    dv = kernel_diff(v)
    e = n - m

    def visit(rows):
        stats["prefixes"] += 1
        a, b = rows[-1]
        aa, bb = rows[-2]
        rhs = Counter()
        for poly, (l, r), sg in ((du, b, 1), (dv, a, -1)):
            rhs.update(offset(poly, l, sg))
            rhs.update(offset(poly, r + 1, -sg))
        rhs.update(offset(stamp(bb, n), t, 1))
        rhs.update(offset(stamp(aa, m), t + e, -1))
        rhs = clean(rhs)
        if not rhs and clean(stamp(b, n)) == clean(offset(stamp(a, m), e, 1)):
            stats["complete"] += 1
            # Point reflection reverses heights in addition to horizontal position.
            c = b[1]  # bottom of A starts at 0
            if any(
                (c - hi, c - lo) != br
                for ((lo, hi), _), (_, br) in zip(rows, reversed(rows))
            ):
                print((m, n, t, u, rows), flush=True)
                stats["nontrivial"] += 1
        if len(rows) >= H + 1:
            return
        al, ah = bounds(rows, 0)
        bl, bh = bounds(rows, 1)
        al = max(-W, al)
        ah = min(W, ah)
        bl = max(-W, bl)
        bh = min(W, bh)
        if not rhs:
            for l in range(max(al, bl), min(ah - m + 1, bh - n + 1) + 1):
                visit(rows + [((l, l + m - 1), (l, l + n - 1))])
        else:
            for lo in range(al, ah + 1):
                for hi in range(lo, ah + 1):
                    c = stamp((lo, hi), n)
                    c.subtract(rhs)
                    bb = interval(c, m)
                    if bb and bl <= bb[0] <= bb[1] <= bh:
                        visit(rows + [((lo, hi), bb)])

    visit([((0, m - 1), (0, n - 1)), (i, j)])


if __name__ == "__main__":
    L, M, W, H = map(int, sys.argv[1:])
    stats = Counter()
    kernels = set()
    intervals = [(l, l + a - 1) for l in range(-L, L + 1) for a in range(1, M + 1)]
    for m, n in ((1, 2), (1, 3), (2, 3), (1, 4), (3, 5), (2, 4)):
        for t in (0, 1):
            for i, j in product(intervals, repeat=2):
                stats["first_pairs"] += 1
                u = middle(m, n, t, i, j)
                if not u or min(u.values()) >= 0:
                    continue
                # Check the original first-row equation exactly after elimination.
                d = conv(row(0, n), row(i[0], i[1] - i[0] + 1))
                d.subtract(conv(row(0, m), row(j[0], j[1] - j[0] + 1)))
                rhs = conv(row(0, n), u)
                rhs.subtract(conv(row(0, m), rev(u, t + n - 1)))
                assert clean(d) == clean(rhs)
                stats["signed_starts"] += 1
                kernels.add((m, n, t, tuple(sorted(u.items()))))
                solve(m, n, t, i, j, u, W, H, stats)
    print(dict(stats), "signed kernels", len(kernels), file=sys.stderr)
