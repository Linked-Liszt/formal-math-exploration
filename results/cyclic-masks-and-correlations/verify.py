"""Exact standard-library checks. Run normally (without -O). About one second."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent
X = (4, 6, 5, 2, 0, 1)
Y = (4, 1, 0, 2, 5, 6)


def stat(seq, offsets):
    return sum(prod(seq[(t + h) % len(seq)] for h in offsets)
               for t in range(len(seq)))


def trace():
    assert sorted(X) == sorted(Y)
    assert all(X[j:] + X[:j] != Y for j in range(6))
    for degree in range(6):
        for offsets in product(range(6), repeat=degree):
            assert stat(X, offsets) == stat(Y, offsets), offsets
    separator = (0, 0, 0, 0, 0, 1)
    sx, sy = stat(X, separator), stat(Y, separator)
    assert sx != sy
    print("9331 ordered offset tuples agree, including degree zero.")
    print("Degree-six separator", separator, "has values", sx, sy)

    # Deng--Moody section 5: Q1 and Q2, before their common (1+3X) factor.
    def expand(second):
        base = (1, 2, 2, 1)
        return tuple(sum(a*b for i, a in enumerate(base) for j, b in enumerate(second)
                         if i+j == h) for h in range(6))

    q1, q2 = expand((5, 0, 2)), expand((4, 1, 2))
    assert q1 == (5, 10, 12, 9, 4, 2) and q2 == (4, 9, 12, 10, 5, 2)
    assert sorted(q1) == sorted(q2)
    assert all(q1[j:] + q1[:j] != q2 for j in range(6))
    for d in range(6):
        for offsets in product(range(6), repeat=d):
            assert stat(q1, offsets) == stat(q2, offsets)
    print("Published intermediate polynomial coefficients also pass all 9331 tests.")


def support(mask, n):
    return {j for j in range(n) if mask >> j & 1}


def profile(points, n):
    return tuple(sum((a + h) % n in points for a in points) for h in range(n))


def canonical(points, n):
    return min(sum(1 << ((sign * j + h) % n) for j in points)
               for sign in (1, -1) for h in range(n))


def orbit_counts(n, maps):
    """Coefficient-wise Burnside average, all subset weights simultaneously."""
    counts = Counter()
    for perm in maps:
        unseen = set(range(n))
        ways = Counter({0: 1})
        while unseen:
            j = next(iter(unseen))
            length = 0
            while j in unseen:
                unseen.remove(j)
                length += 1
                j = perm[j]
            ways.update({k + length: v for k, v in ways.items()})
        counts.update(ways)
    assert all(v % len(maps) == 0 for v in counts.values())
    return {k: v // len(maps) for k, v in counts.items()}


def census():
    rows = defaultdict(dict)
    examples = {}
    for line in (ROOT / "census.txt").read_text().splitlines():
        if line.startswith("#"):
            examples[k] = list(map(int, line.split()[3:]))
        else:
            k, size, count = map(int, line.split())
            assert size not in rows[k] and count > 0
            rows[k][size] = count
    assert set(rows) == set(examples) == set(range(17))
    maps = [[(sign * j + h) % 32 for j in range(32)]
            for sign in (1, -1) for h in range(32)]
    totals = orbit_counts(32, maps)
    for k, row in rows.items():
        assert sum(r * v for r, v in row.items()) == totals[k] == totals[32-k]
        masks = examples[k]
        assert len(set(masks)) == len(masks) == max(row)
        subsets = [support(m, 32) for m in masks]
        assert all(len(s) == k and canonical(s, 32) == m for s, m in zip(subsets, masks))
        assert len({profile(s, 32) for s in subsets}) == 1
    # Independent six-point row: every translation orbit meets the sets containing 0.
    # Compute canonical masks using only transformations that move a member to 0,
    # minimizing the sorted point tuple (a different canonical convention).
    seen = set()
    counts = Counter()
    for rest in combinations(range(1, 32), 5):
        points = (0,) + rest
        if points in seen:
            continue
        images = {tuple(sorted(sign * (j - h) % 32 for j in points))
                  for h in points for sign in (1, -1)}
        seen.update(images)
        counts[profile(set(points), 32)] += 1
    assert Counter(counts.values()) == rows[6]
    print("Burnside totals and maximum examples agree at every weight.")
    print("Maximum fiber", max(max(row) for row in rows.values()), "at weights 12 and 20.")


def ads():
    from math import gcd
    # Check orbit sizes independently of the fixed-weight bit-mask generator.
    rot = [[(i + t) % 27 for i in range(27)] for t in range(27)]
    affine = [[(u * i + t) % 27 for i in range(27)]
              for u in range(27) if gcd(u, 27) == 1 for t in range(27)]
    counts_a, counts_b = orbit_counts(27, affine), orbit_counts(27, rot)
    pair_maps = [[min(j*u % 55, -j*u % 55)-1 for j in range(1, 28)]
                 for u in range(1, 55) if gcd(u, 55) == 1]
    cases = orbit_counts(27, pair_maps)
    logs = (ROOT / "ads.log").read_text().splitlines()
    splits = {}
    for k in (21, 27):
        low, remainder = divmod(k*(k-1), 53)
        t = 53 - remainder
        splits[k] = {a for a in range((k+1)//2, k+1)
                     if any((2*a-k)**2 == k-(low+1)+t-2*j for j in
                            range(0, 27, 2) if 0 <= t-j <= 26)}
    assert splits == {21: {12}, 27: {14, 15, 16}}
    for k, aa in splits.items():
        for a in sorted(aa):
            for chunk in range(8):
                fields = logs.pop(0).split()
                assert fields[:6] == ["EXHAUST", str(k), str(a), str(chunk),
                                      f"A={counts_a[a]}", f"B={counts_b[k-a]}"]
                assert int(fields[6].removeprefix("pairs=")) >= 0
    for k, chunks in [(24, 64), (25, 4), (26, 1)]:
        patterns = cases[(k*(k-1) % 54)//2]
        for i in range(chunks):
            expected = len(range(i, patterns, chunks))
            assert logs.pop(0) == f"EXHAUST {k} chunk {i}/{chunks} cases {expected} of {patterns}"
    assert not logs
    rank_rows = (ROOT / "parity54.log").read_text().splitlines()
    ranks = {int(s.split()[1]): int(s.split()[3]) for s in rank_rows[:-1]}
    assert sum(ranks.values()) == counts_a[9]
    assert sum(n << (27-r) for r, n in ranks.items()) == 314834944
    assert rank_rows[-1] == "EXHAUST including zero vectors 314834944"
    print("All ADS search chunks accounted for; see replay.py to rerun the exclusions.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trace", action="store_true", help="check just the self-contained gap witness")
    args = parser.parse_args()
    trace()
    if not args.trace:
        ads()
        census()
