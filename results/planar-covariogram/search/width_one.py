"""Interval search for (f+h y) flips; O(depth * box width) per branch apart from bounded cache."""

import sys
from functools import lru_cache
from collections import Counter
from signed_rows import bounds


def stamp(i, n):
    # (1-x^n)(1-x)*indicator of interval [l,r].
    l, r = i
    r += 1
    c = Counter((l, r + n))
    c[l + n] -= 1
    c[r] -= 1
    return c


def clean(c):
    return {p: k for p, k in c.items() if k}


def interval(c, n):
    v = clean(c)
    if not v:
        return None
    i = min(v), max(v) - 1 - n
    return i if i[0] <= i[1] and clean(stamp(i, n)) == v else None


def direct(rows, m, n):
    """Recover the dense two-row tile and independently check both products."""
    prev = []
    for (lo, hi), (bl, bh) in rows:
        remainder = set(range(lo, hi + 1))
        for t in prev:
            tile = set(range(t, t + n))
            if not tile <= remainder:
                return False
            remainder -= tile
        new = []
        while remainder:
            x = min(remainder)
            tile = set(range(x, x + m))
            if not tile <= remainder:
                return False
            remainder -= tile
            new.append(x)
        if any(b - a != m + n for a, b in zip(new, new[1:])):
            return False
        rev = Counter(t + i for t in new for i in range(n))
        rev.update(t + n - m + i for t in prev for i in range(m))
        if rev != Counter(range(bl, bh + 1)):
            return False
        prev = new
    return not prev


def run(m, n, W, H):
    stats = Counter()

    @lru_cache(maxsize=8192)
    def alternatives(key):
        # R has minimum exponent 0; that exponent must come from one of
        # the eight endpoints in the two stamps. Bound only row lengths.
        r = dict(key)
        pairs = set()
        for side, known, other in ((0, n, m), (1, m, n)):
            for length in range(1, 2 * W + 2):
                for lo in (0, -known, -length, -known - length):
                    i = lo, lo + length - 1
                    if side == 0:
                        c = stamp(i, known)
                        c.subtract(r)
                    else:
                        c = stamp(i, known)
                        c.update(r)
                    j = interval(c, other)
                    if j and j[1] - j[0] <= 2 * W:
                        pairs.add((i, j) if side == 0 else (j, i))
        return tuple(pairs)

    def visit(rows):
        stats["prefix"] += 1
        a, b = rows[-1]
        shift = n - m
        c = stamp(b, n)
        c.subtract(stamp((a[0] + shift, a[1] + shift), m))
        r = clean(c)
        if not r:
            stats["complete"] += 1
            assert direct(rows, m, n)
            t = rows[-1][1][1]
            if any(
                (t - hi, t - lo) != br
                for ((lo, hi), _), (_, br) in zip(rows, reversed(rows))
            ):
                stats["nontrivial"] += 1
        if len(rows) >= H + 1:
            return
        amin, bmin = -W, -W
        amax, bmax = W, W
        if len(rows) >= 2:
            al, ah = bounds(rows, 0)
            bl, bh = bounds(rows, 1)
            amin = max(amin, al)
            amax = min(amax, ah)
            bmin = max(bmin, bl)
            bmax = min(bmax, bh)
        if amin > amax or bmin > bmax:
            return
        if r:
            origin = min(r)
            key = tuple(sorted((p - origin, k) for p, k in r.items()))
            for (l, h), (s, t) in alternatives(key):
                l += origin
                h += origin
                s += origin
                t += origin
                if amin <= l <= h <= amax and bmin <= s <= t <= bmax:
                    visit(rows + [((l, h), (s, t))])
        else:
            for l in range(max(amin, bmin), min(amax - m + 1, bmax - n + 1) + 1):
                visit(rows + [((l, l + m - 1), (l, l + n - 1))])

    visit([((0, m - 1), (0, n - 1))])
    return stats


if __name__ == "__main__":
    M, W, H = map(int, sys.argv[1:])
    for n in range(2, M + 1):
        for m in range(1, n):
            print(m, n, dict(run(m, n, W, H)), flush=True, file=sys.stderr)
