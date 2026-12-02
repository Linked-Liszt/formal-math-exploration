"""Exact standalone checks for planar lattice covariogram pairs (small working sets)."""

from collections import Counter
from itertools import combinations


def add(p, q):
    return p[0] + q[0], p[1] + q[1]


def sub(p, q):
    return p[0] - q[0], p[1] - q[1]


def norm(points):
    pts = set(points)
    anchor = min(pts)
    return frozenset(sub(p, anchor) for p in pts)


def neg(points):
    return {(-x, -y) for x, y in points}


def profile(points):
    return Counter(sub(p, q) for p in points for q in points)


def turn(a, b, c):
    x, y = sub(b, a)
    u, v = sub(c, a)
    return x * v - y * u


def hull(points):
    ordered = sorted(set(points))

    def half(seq):
        chain = []
        for p in seq:
            while len(chain) >= 2 and turn(chain[-2], chain[-1], p) <= 0:
                chain.pop()
            chain.append(p)
        return chain

    return half(ordered)[:-1] + half(reversed(ordered))[:-1]


def fill(vertices):
    edges = list(zip(vertices, vertices[1:] + vertices[:1]))
    xs, ys = zip(*vertices)
    return {
        (x, y)
        for x in range(min(xs), max(xs) + 1)
        for y in range(min(ys), max(ys) + 1)
        if all(turn(a, b, (x, y)) >= 0 for a, b in edges)
    }


def tilings(a, s):
    # The two factors start at the lexicographic minimum zero. The first
    # uncovered point must be the origin of the next translate of s.
    remaining = set(a)
    t = []
    while remaining:
        p = min(remaining)
        tile = {add(p, q) for q in s}
        if not tile <= remaining:
            return None
        remaining -= tile
        t.append(p)
    return t


def explanation(a, b):
    a, b = norm(a), norm(b)
    rest = sorted(a - {(0, 0)})
    for k in range(1, len(a) + 1):
        if k * k > len(a):
            break
        if len(a) % k:
            continue
        for extra in combinations(rest, k - 1):
            s = ((0, 0),) + extra
            t = tilings(a, s)
            if t is None:
                continue
            flip = {sub(p, q) for p in s for q in t}
            if norm(flip) == b:
                return s, t
            if norm(neg(flip)) == b:
                return t, s
    return None


def check(a, b):
    for pts in (a, b):
        h = hull(pts)
        assert len(h) >= 3 and fill(h) == set(pts)
    assert profile(a) == profile(b)
    assert norm(b) not in (norm(a), norm(neg(a)))
    return explanation(a, b)


def benchmark(k):
    s = {(0, 0), (k + 1, -1), (k, 1)}
    t = {(x, 0) for x in range(k + 1)} | {(x, 1) for x in range(k)}
    return {add(p, q) for p in s for q in t}, {sub(p, q) for p in s for q in t}


def check_benchmarks():
    for k in (1, 2, 3):
        a, b = benchmark(k)
        factors = check(a, b)
        assert factors is not None
        print(
            f"{len(a)}-point published-family benchmark: flip sizes",
            *(len(f) for f in factors),
        )

    # Daurat–Gérard–Nivat parameters identified after Bianchi's Example 6.5.
    tri = {(0, 0), (1, 0), (0, 1)}
    sites = {(0, 0), (2, -1), (1, -2)}
    a = {add(p, q) for p in sites for q in tri}
    b = {sub(p, q) for p in sites for q in tri}
    assert check(a, b) is not None
    print("Daurat–Gérard–Nivat benchmark: 9 sites and a 3-by-3 flip.")

    # Gardner–Gronchi–Zong coordinates as tabulated by Grimm and Baake, Eq. (1).
    columns = (
        [(0, 0), (0, 3), (1, 5), (3, 5), (4, 5)],
        [(0, 1), (0, 4), (2, 5), (3, 5), (5, 5)],
    )
    a, b = [
        {(x, y) for x, (lo, hi) in enumerate(c) for y in range(lo, hi + 1)}
        for c in columns
    ]
    factors = check(a, b)
    assert factors is not None
    print("Gardner–Gronchi–Zong benchmark: flip sizes", *(len(f) for f in factors))


def check_six_point_lift():
    a = {(0, 0), (1, 0), (-2, 1), (-2, 2), (0, 2), (-1, 3)}
    b = {(0, 0), (1, 0), (2, 1), (-1, 2), (1, 2), (-1, 3)}
    assert profile(a) == profile(b) and norm(b) not in (norm(a), norm(neg(a)))
    assert explanation(a, b) is None
    assert len(fill(hull(a)) - a) == len(fill(hull(b)) - b) == 3
    print(
        "Six-point negative control: no direct flip, three hull sites missing in each set."
    )


def signed_residual(a, b):
    # F B - H A, with H the translated reciprocal of F.
    f = {(0, 0): 1, (2, 1): 1, (1, 1): -1, (1, 2): 1}
    h = {(0, 0): 1, (-1, 1): 1, (0, 1): -1, (1, 2): 1}
    out = Counter()
    for kernel, pts, sign in ((f, b, 1), (h, a, -1)):
        for off, weight in kernel.items():
            for p in pts:
                out[add(p, off)] += sign * weight
    return {p: v for p, v in out.items() if v}


def check_signed_flip():
    # The first-row argument in NOTES gives these two possibilities.
    bottom = {(0, 0), (1, 0)}
    layer = []
    for ar, br in ((range(3, 4), range(-1, 0)), (range(0, 4), range(-1, 3))):
        layer.append((bottom | {(x, 1) for x in ar}, bottom | {(x, 1) for x in br}))
    counts = [1]
    complete = []
    j = 2
    while layer:
        counts.append(len(layer))
        children = []
        for a, b in layer:
            residual = signed_residual(a, b)
            if not residual:
                complete.append((a, b))
            assert all(y >= j for x, y in residual)
            delta = {x: v for (x, y), v in residual.items() if y == j}
            # Extrapolate from y=0,1. If a future point violates these
            # bounds its segment to a bottom endpoint forces a missing
            # integer at y=1. Test all intervals within the coarse bounds.
            old = [x for x, y in a if y == 1]
            low = j * (min(old) - 1) + 1
            high = j * max(old)
            for lo in range(low, high + 1):
                for hi in range(lo, high + 1):
                    row = set(range(lo, hi + 1))
                    brow = {
                        x: int(x in row) - delta.get(x, 0) for x in row | delta.keys()
                    }
                    if any(v not in (0, 1) for v in brow.values()):
                        continue
                    bs = sorted(x for x, v in brow.items() if v)
                    if not bs or bs[-1] - bs[0] + 1 != len(bs):
                        continue
                    aa = a | {(x, j) for x in row}
                    bb = b | {(x, j) for x in bs}
                    if fill(hull(aa)) == aa and fill(hull(bb)) == bb:
                        children.append((aa, bb))
        layer = children
        j += 1
    assert counts == [1, 2, 2, 2, 10, 1] and len(complete) == 1
    a, b = complete[0]
    assert len(a) == 16 and norm(b) == norm(neg(a))
    print(
        "Signed six-point-family flip: prefix counts",
        counts,
        "and one completion, a 16-point reflection.",
    )


def check_ledger():
    import json
    from pathlib import Path

    ledger = Path(__file__).with_name("pairs.jsonl")
    if not ledger.is_file():
        print("Pair ledger absent. Only the built-in examples were checked.")
        return
    totals = Counter()
    for line in ledger.read_text().splitlines():
        rec = json.loads(line)
        ah, bh, s, t = [
            [tuple(p) for p in rec[key]] for key in ("A_hull", "B_hull", "S", "T")
        ]
        a, b = fill(ah), fill(bh)
        assert set(hull(a)) == set(ah) and set(hull(b)) == set(bh)
        assert len(a) == len(b) == rec["n"] == len(s) * len(t)
        assert profile(a) == profile(b)
        assert norm(b) not in (norm(a), norm(neg(a)))
        assert norm(add(p, q) for p in s for q in t) == norm(a)
        assert norm(sub(p, q) for p in s for q in t) == norm(b)
        totals.update(rec["searches"])
    print("Exact pair certificates checked", dict(totals))


if __name__ == "__main__":
    check_benchmarks()
    check_six_point_lift()
    check_signed_flip()
    check_ledger()
