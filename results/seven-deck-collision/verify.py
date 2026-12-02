"""Exact binary subsequence-deck witness check and optional exhaustive census (Python 3)."""

import argparse
import json
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb
from pathlib import Path

WITNESS = "100011001100010011010010001100110001011000100110"
# Each line lists the unique member starting in 1. Its partner is given explicitly.
PAIRS6 = [
    ("100001110000011010000011100001", "011000001110001000011100000110"),
    ("100111110001111011100011111001", "011110001111101001111100011110"),
    ("100001110000010110000011100001", "011000001110000100011100000110"),
    ("100111110001110111100011111001", "011110001111100101111100011110"),
]
FIRST = [2, 4, 7, 12, 16, 30, 48]


def embeddings(word, pattern):
    """Extend embeddings of successive pattern prefixes, using each index at most once."""
    count = [1] + [0] * len(pattern)
    for bit in word:
        for j in range(len(pattern), 0, -1):
            if bit == pattern[j - 1]:
                count[j] += count[j - 1]
    return count[-1]


def deck(word, k):
    return [embeddings(word, p) for p in product("01", repeat=k)]


def check_pair(x, y, k):
    if x == y or len(x) != len(y) or len(x) < k or set(x + y) - set("01"):
        raise ValueError("expected two different binary words of equal length >= k")
    a, b = deck(x, k), deck(y, k)
    if sum(a) != comb(len(x), k) or a != b:
        raise ValueError("deck mismatch")


def witness_checks():
    for x, y in PAIRS6:
        check_pair(x, y, 6)
        a, b = deck(x, 7), deck(y, 7)
        i = next(i for i in range(128) if a[i] != b[i])
        print(x, y, f"separated by {i:07b} ({a[i]}, {b[i]})")
    check_pair(WITNESS, WITNESS[::-1], 7)
    print("48-bit reversal pair agrees in all 128 counts,", comb(48, 7), "embeddings per word")


def pack(numbers, width):
    """Linear encoding in a power-of-two base, lowest-degree entry first."""
    return sum(value << (width * j) for j, value in enumerate(numbers))


def fractional_signature(i, parity, k, denominator, width):
    # Even positions are tested at origin 1 and odd positions at origin 0.
    x = Fraction(i - (1 - parity), 2)
    value = Fraction(1)
    residues = []
    for j in range(k):
        scaled = denominator * value
        assert scaled.denominator == 1
        residues.append(int(scaled) % denominator)
        value = value * (x - j) / (j + 1)
    return pack(residues, width)


def ternary_assignments(indices, n, modular, exact):
    """Enumerate (fractional code, moment code, positive mask, negative mask)."""
    rows = [(0, 0, 0, 0)]
    for i in indices:
        a, b, bit = modular[i], exact[i], 1 << i
        positive = [(s+a, t+b, p|bit, m) for s, t, p, m in rows]
        negative = [(s-a, t-b, p, m|bit) for s, t, p, m in rows] if i else []
        rows = ([] if i in (0, n-1) else rows) + positive + negative
    return rows


def admissible_halves(n, k, parity, exact):
    """Match the two quarters on all fractional residues simultaneously."""
    positions = list(range(parity, n, 2))
    denominator = 4 ** (k - 1)
    # Offset each signed digit into [0, 2*bias] before taking its residue.
    bias = (n+1) * denominator
    width = (2*bias).bit_length()
    offset = pack([bias] * k, width)
    mask = pack([denominator-1] * k, width)
    modular = {i: fractional_signature(i, parity, k, denominator, width) for i in positions}
    mid = len(positions) // 2
    groups = defaultdict(list)
    for s, t, p, m in ternary_assignments(positions[:mid], n, modular, exact):
        groups[(offset+s) & mask].append((t, p, m))
    for s, t, p, m in ternary_assignments(positions[mid:], n, modular, exact):
        for u, q, r in groups.get((offset-s) & mask, ()):
            yield t+u, p|q, m|r


def subsets(columns):
    rows = [(0, 0)]
    for coeff, mask in columns:
        rows += [(v+coeff, used|mask) for v, used in rows]
    return rows


def two_marks(n, k):
    """J^a 1 J^b 1, with J a wildcard. Encode the whole vector exactly."""
    powers = [(a, b) for a in range(k-1) for b in range(k-1-a)]
    width = (2 * max(comb(n, j) for j in range(k+1)) + 1).bit_length()
    return {(i, j): pack((comb(i,a)*comb(j-i-1,b) for a,b in powers), width)
            for i,j in combinations(range(n), 2)}


def indices(mask):
    while mask:
        lowest = mask & -mask
        yield lowest.bit_length() - 1
        mask -= lowest


def completions(n, plus, minus, weights):
    """Solve the exact linear equations in the bits common to both words."""
    p, m = list(indices(plus)), list(indices(minus))
    target = (sum(weights[ij] for ij in combinations(m, 2))
              - sum(weights[ij] for ij in combinations(p, 2)))
    free = ((1 << n)-1) ^ (plus | minus)
    cols = []
    for i in indices(free):
        coeff = (sum(weights[min(i,j), max(i,j)] for j in p)
                 - sum(weights[min(i,j), max(i,j)] for j in m))
        cols.append((coeff, 1 << i))
    mid = len(cols)//2
    groups = defaultdict(list)
    for v, mask in subsets(cols[:mid]):
        groups[v].append(mask)
    for v, mask in subsets(cols[mid:]):
        for other in groups.get(target-v, ()):
            yield mask|other


def census(n, k):
    if not 1 <= k <= 7 or not k <= n <= 50:
        raise ValueError("supported range: 1 <= k <= 7, k <= n <= 50")
    width = (2 * max(comb(n,j) for j in range(k+1)) + 1).bit_length()
    exact = [pack((comb(i,j) for j in range(k)), width) for i in range(n)]
    weights = two_marks(n, k)
    evens = defaultdict(list)
    totals = [0]*4
    pairs = []
    for t,p,m in admissible_halves(n,k,0,exact):
        evens[t].append((p,m))
        totals[0] += 1
    for t,p,m in admissible_halves(n,k,1,exact):
        totals[1] += 1
        for q,r in evens.get(-t, ()):
            plus, minus = p|q, m|r
            totals[2] += 1
            for common in completions(n, plus, minus, weights):
                totals[3] += 1
                x, y = (format(s | common, f"0{n}b")[::-1] for s in (plus, minus))
                if deck(x,k) == deck(y,k):
                    pairs.append([x,y])
    return dict(n=n, k=k, counts=totals, pairs=sorted(pairs))


def reversal_search(n, k):
    """At even length one parity fixes the entire antisymmetric difference."""
    if n % 2 or not 1 <= k <= min(n,7) or n > 50:
        raise ValueError("supply an even supported length")
    width = (2 * max(comb(n,j) for j in range(k+1)) + 1).bit_length()
    exact = [pack((comb(i,j)-comb(n-1-i,j) for j in range(k)), width)
             for i in range(n)]
    weights = two_marks(n,k)
    pairs = []
    def reflect(mask):
        return sum(1 << (n-1-i) for i in indices(mask))
    for moment, p, m in admissible_halves(n,k,0,exact):
        if moment:
            continue
        plus, minus = p|reflect(m), m|reflect(p)
        for common in completions(n, plus, minus, weights):
            if common == reflect(common):
                w = format(plus|common, f"0{n}b")[::-1]
                if deck(w,k) == deck(w[::-1],k):
                    pairs.append([w,w[::-1]])
    return sorted(pairs)


def brute(n, k):
    """Direct enumeration for the small-regression oracle; shares no census filters."""
    buckets = defaultdict(list)
    for bits in product("01", repeat=n):
        w = "".join(bits)
        key = tuple(deck(w,k))
        buckets[key].append(w)
    return sorted([max(x,y),min(x,y)] for group in buckets.values()
                  for x,y in combinations(group,2) if x[0]!=y[0] and x[-1]!=y[-1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--census", nargs=2, type=int, metavar=("N","K"))
    group.add_argument("--reversals", nargs=2, type=int, metavar=("EVEN_N","K"))
    group.add_argument("--all", type=Path, metavar="CHECKPOINT_DIR")
    group.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.census:
        print(json.dumps(census(*args.census)))
    elif args.reversals:
        print(json.dumps(reversal_search(*args.reversals)))
    elif args.all:
        args.all.mkdir(parents=True, exist_ok=True)
        for k, last in enumerate(FIRST, 1):
            for n in range(k,last+1):
                path = args.all / f"k{k}-n{n}.json"
                if path.exists():
                    row = json.loads(path.read_text())
                else:
                    row = census(n,k)
                    tmp = path.with_suffix(".partial")
                    tmp.write_text(json.dumps(row)+"\n")
                    tmp.replace(path)
                assert (row["n"], row["k"]) == (n, k)
                assert bool(row["pairs"]) == (n == last)
                if (n, k) in ((30, 6), (48, 7)):
                    words = [w for pair in row["pairs"] for w in pair]
                    assert len(set(words)) == len(words)
                if (n,k) == (30,6):
                    assert row["pairs"] == sorted(map(list, PAIRS6))
                if (n,k) == (48,7):
                    assert len(row["pairs"]) == 6 and [WITNESS,WITNESS[::-1]] in row["pairs"]
                    assert all(y == x[::-1] for x, y in row["pairs"])
                print(n, k, *row["counts"], len(row["pairs"]), flush=True)
    elif args.self_test:
        for n in range(1,9):
            for k in range(1,min(7,n)+1):
                assert census(n,k)["pairs"] == brute(n,k)
        try:
            check_pair(WITNESS, "1"+WITNESS[::-1][1:], 7)
        except ValueError:
            pass
        else:
            raise AssertionError("accepted a corrupted witness")
        print("small exhaustive comparison and negative witness test passed")
    else:
        witness_checks()


if __name__ == "__main__":
    main()
