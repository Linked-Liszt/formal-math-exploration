"""Exact singleton-ray census and checks of the family and Section 3 examples.
Default: n <= 12 in about 4 s; --extended: n <= 14 in about 2 min (< 1 GB).
"""

from collections import Counter
from functools import cache
from itertools import groupby, permutations
from argparse import ArgumentParser
from time import monotonic


def involutions(p, remaining):
    if not remaining:
        yield p
        return
    i, *rest = remaining
    p[i] = i
    yield from involutions(p, rest)
    for j in rest:
        p[i], p[j] = j, i
        yield from involutions(p, [k for k in rest if k != j])


def unique(n, ray):
    # DP state: unused rows and columns, residual multiset (packed nibbles).
    # A separate bit mask marks indices whose residual count is positive.
    assert sum(ray) == n and all(0 <= c < 16 for c in ray)
    packed = sum(c << (4 * k) for k, c in enumerate(ray))
    support = sum(1 << k for k, c in enumerate(ray) if c)

    @cache
    def count(rows, columns, residual, support):
        if not rows:
            return 1
        scan = rows
        best = n + 1
        while scan:
            row = scan & -scan
            scan ^= row
            i = row.bit_length() - 1
            options = columns & (support >> i)
            size = options.bit_count()
            if not size:
                return 0
            if size < best:
                best, chosen, choices = size, i, options
        total = 0
        while choices:
            column = choices & -choices
            choices ^= column
            k = chosen + column.bit_length() - 1
            new = residual - (1 << (4 * k))
            active = support if (new >> (4 * k)) & 15 else support ^ (1 << k)
            total += count(rows ^ (1 << chosen), columns ^ column, new, active)
            if total >= 2:
                return 2
        return total

    full = (1 << n) - 1
    answer = count(full, full, packed, support) == 1
    count.cache_clear()
    return answer


def histogram(p):
    ray = [0] * (2 * len(p) - 1)
    for i, j in enumerate(p):
        ray[i + j] += 1
    return bytes(ray)


def census(n):
    # Two distinct involutions in one fiber already rule out uniqueness.
    candidates = Counter()
    for p in involutions([0] * n, list(range(n))):
        candidates[histogram(p)] += 1
    lengths = Counter()
    for ray, multiplicity in candidates.items():
        if multiplicity == 1 and unique(n, ray):
            longest = max(
                sum(1 for _ in group) for flag, group in groupby(ray, bool) if flag
            )
            lengths[longest] += 1
    return sorted(lengths.items())


def check_family():
    for m in range(1, 7):
        n = 4 * m + 1
        p = list(range(n))
        for t in range(m):
            for i, j in [(t, 3 * m - 1 - 2 * t), (3 * m + 1 + t, 3 * m - 2 - 2 * t)]:
                p[i], p[j] = j, i
        ray = [0] * (2 * n - 1)
        for t in range(m):
            ray[2 * m + t] = ray[5 * m + t] = 2
        ray[6 * m] = 1
        assert sorted(p) == list(range(n))
        assert histogram(p) == bytes(ray) and unique(n, ray)
        if m == 2:
            assert p == [5, 3, 8, 1, 7, 0, 6, 4, 2]


def check_section_three():
    examples = [
        (["1267534", "1275634", "1267453"], "1010000212000", 3),
        (["531642", "526134", "461253"], "00111011100", 6),
        (["17543628", "16547328"], "100000320010001", 3),
        (["2341", "4123"], "0102010", 2),
    ]
    for words, counts, size in examples:
        ray = bytes(map(int, counts))
        n = len(words[0])
        for word in words:
            assert histogram([int(j) - 1 for j in word]) == ray
        assert sum(histogram(p) == ray for p in permutations(range(n))) == size
    p, q = (1, 2, 4, 3, 0), (1, 3, 4, 0, 2)
    assert histogram(p) == histogram(q)
    assert tuple(p.index(i) for i in range(len(p))) != q


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument(
        "--extended", action="store_true", help="also census orders 13 and 14"
    )
    options = parser.parse_args()
    check_section_three()
    check_family()
    expected = [
        (),
        (1,),
        (2,),
        (4,),
        (9,),
        (18, 2),
        (42, 7),
        (90, 24),
        (206, 71),
        (465, 198, 2),
        (1063, 536, 9),
        (2409, 1432, 34),
        (5514, 3728, 111),
        (12544, 9645, 334, 2),
        (28624, 24662, 951, 11),
    ]
    for n in range(1, 15 if options.extended else 13):
        start = monotonic()
        lengths = census(n)
        assert lengths == list(enumerate(expected[n], 1))
        print(n, lengths, round(monotonic() - start, 2), flush=True)
