"""Exact bounded interval search for height-three signed factors; one DFS at a time."""

from collections import Counter
from itertools import product
from signed_rows import bounds
from verify import hull
import sys


def reducible(kern):
    # A proper factor of degree 1 in y has both end coefficients units.
    width = max(x for x, y in kern) - min(x for x, y in kern)
    for z in range(-width, width + 1):
        for sign in (-1, 1):
            c = Counter()
            for (x, y), v in kern.items():
                c[x + z * y] += v * sign**y
            if not any(c.values()):
                return True
    return False


def stamp(kern, rows):
    # Delta is the forced A_j-B_j. Store by finite differences in x.
    ends = Counter()
    for degree, ku, kv in kern:
        if len(rows) < degree:
            continue
        a, b = rows[-degree]
        for u, (l, r), sign in ((ku, b, 1), (kv, a, -1)):
            for k, v in u.items():
                ends[l + k] += v * sign
                ends[r + 1 + k] -= v * sign
    value = 0
    start = None
    blocks = []
    for x in sorted(ends):
        if not ends[x]:
            continue
        if value:
            blocks.append((value, start, x - 1))
        value += ends[x]
        if abs(value) > 1:
            return None
        start = x
    assert value == 0
    return blocks


def alternatives(blocks, al, ar, bl, br):
    if not blocks:
        for l in range(max(al, bl), min(ar, br) + 1):
            for r in range(l, min(ar, br) + 1):
                yield (l, r), (l, r)
    elif len(blocks) == 1:
        v, l, r = blocks[0]
        # Both intervals must be occupied in this search.
        for h in range(max(al, bl), l):
            yield ((h, r), (h, l - 1)) if v > 0 else ((h, l - 1), (h, r))
        for h in range(r + 1, min(ar, br) + 1):
            yield ((l, h), (r + 1, h)) if v > 0 else ((r + 1, h), (l, h))
    elif len(blocks) == 2:
        (u, l, r), (v, s, t) = blocks
        if u == v:
            assert r + 1 < s
            yield ((l, t), (r + 1, s - 1)) if u > 0 else ((r + 1, s - 1), (l, t))
        else:
            yield ((l, r), (s, t)) if u > 0 else ((s, t), (l, r))
            if r + 1 < s:
                yield ((l, s - 1), (r + 1, t)) if u > 0 else ((r + 1, t), (l, s - 1))
    # Three separated nonzero blocks cannot be an interval difference.


def search(e, p, q, m, W, H, budget, stats):
    reflect = lambda v: {e - k: w for k, w in v.items()}
    kern = ((1, p, reflect(q)), (2, q, reflect(p)), (3, {e: 1}, {e: 1}))
    nodes = 0

    def visit(rows):
        nonlocal nodes
        nodes += 1
        delta = stamp(kern, rows)
        if delta is None:
            return
        if not delta and rows[-1][0] == rows[-1][1]:
            # Check the next two residual coefficients with empty future slices.
            # Using the already aligned extremal row cancels degree j+2.
            tail = Counter()
            for deg, u, v in kern[1:]:
                if len(rows) < deg - 1:
                    continue
                a, b = rows[-(deg - 1)]
                for poly, (l, r), sign in ((u, b, 1), (v, a, -1)):
                    for k, w in poly.items():
                        tail[l + k] += w * sign
                        tail[r + 1 + k] -= w * sign
            if not any(tail.values()):
                stats["complete"] += 1
                t = rows[-1][1][1]
                if any(
                    (t - hi, t - lo) != b
                    for ((lo, hi), _), (_, b) in zip(rows, reversed(rows))
                ):
                    stats["nontrivial"] += 1
                    print((e, p, q, rows), flush=True)
        if len(rows) >= H + 1 or nodes >= budget:
            return
        al = bl = -W
        ar = br = W
        if len(rows) >= 2:
            l, r = bounds(rows, 0)
            al = max(al, l)
            ar = min(ar, r)
            l, r = bounds(rows, 1)
            bl = max(bl, l)
            br = min(br, r)
        if al > ar or bl > br:
            return
        for a, b in alternatives(delta, al, ar, bl, br):
            if nodes >= budget:
                break
            if a[0] >= al and a[1] <= ar and b[0] >= bl and b[1] <= br:
                visit(rows + [(a, b)])

    visit([((0, m - 1), (0, m - 1))])
    stats["nodes"] += nodes
    if nodes >= budget:
        stats["budget"] += 1


if __name__ == "__main__":
    R, M, W, H, budget = map(int, sys.argv[1:])
    stats = Counter()
    for e in (0, 1, 2):
        js = tuple(range(-R, R + e + 1))
        options = [
            a
            for a in product((-1, 0, 1), repeat=len(js))
            if sum(v != 0 for v in a) >= 2
        ]
        for a, b in product(options, repeat=2):
            if (a, b) >= (b[::-1], a[::-1]) or -1 not in a + b:
                continue
            p = {x: v for x, v in zip(js, a) if v}
            q = {x: v for x, v in zip(js, b) if v}
            f = {(0, 0): 1, (e, 3): 1}
            f.update({(x, 1): v for x, v in p.items()})
            f.update({(x, 2): v for x, v in q.items()})
            if any(f[v] < 0 for v in hull(f)) or reducible(f):
                continue
            stats["kernels"] += 1
            for m in range(1, M + 1):
                search(e, p, q, m, W, H, budget, stats)
    print(dict(stats), file=sys.stderr)
