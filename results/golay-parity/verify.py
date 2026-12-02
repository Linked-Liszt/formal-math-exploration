"""Exact literal-row certificate and optional restricted lift search (standard library, <100 MB)."""
import argparse
from itertools import combinations, product
from math import isqrt

BITS = (
    "1100111010110011101000000101100000010110110011101011111010011100111010001100010111111010010000010110",
    "1100111010001100010100000101101111101001001100010111111010011100111010110011101011111010011111101001",
)
LENGTHS = (2, 4, 5, 10, 20, 25, 50, 100)


def decode(bits):
    assert len(bits) == 100 and set(bits) == {"0", "1"}
    return tuple(1 if b == "1" else -1 for b in bits)


def compress(row, d):
    return tuple(sum(row[i::d]) for i in range(d))


def correlation(row, s):
    return sum(a * row[(i + s) % len(row)] for i, a in enumerate(row))


def spectrum_ok(rows):
    a, b = rows
    return all(correlation(a, s) + correlation(b, s) == (200 if s == 0 else 0)
               for s in range(len(a) // 2 + 1))


def certificate(rows):
    a, b = rows
    assert (sum(a), sum(b)) == (2, 14)
    assert tuple(sum(r[::2]) - sum(r[1::2]) for r in rows) == (10, 10)
    for s in range(1, 100):
        assert correlation(a, s) + correlation(b, s) == 0, s
        assert sum(a[i]*a[i+s] + b[i]*b[i+s] for i in range(100-s)) == 0, s
    for d in LENGTHS[:-1]:
        compressed = tuple(compress(r, d) for r in rows)
        assert spectrum_ok(compressed)
        print("length", d, *compressed)
    print("All 99 periodic and all 99 aperiodic checks passed.")


def representations(v):
    return [(a, isqrt(2*v - a*a)) for a in range(isqrt(v) + 1)
            if isqrt(2*v - a*a)**2 == 2*v - a*a]


# Search the block-product lifts of the concrete length-10 compression.
# For fixed inner rows U,V, the length-10 compression depends only on the
# sums of C,D. Length 20 distinguishes their even and odd sums as well.
U = (1, 1, -1, -1, 1, 1, 1, -1, 1, -1)
V = (1, 1, 1, 1, 1, -1, 1, -1, -1, 1)


def blocks(c, d):
    p = [(u+v)//2 for u, v in zip(U, V)]
    q = [(u-v)//2 for u, v in zip(U, V)]
    return (tuple(i*r + j*t for i,j in zip(c, d) for r,t in zip(p,q)),
            tuple(j*r - i*t for i,j in zip(c[::-1], d[::-1]) for r,t in zip(p,q)))


def rows_of_sum(total):
    for positive in combinations(range(10), (10 + total) // 2):
        yield tuple(1 if i in positive else -1 for i in range(10))


def lift_search(rows):
    # Each length is a divisor of 100. Incomparable divisors are additional
    # independent filters on a block assignment, not lifts of each other.
    target10 = tuple(compress(r, 10) for r in rows)
    target20 = tuple(compress(r, 20) for r in rows)
    levels = (10, 2, 5, 4, 20, 25, 50, 100)
    passed = dict.fromkeys(levels, 0)
    extensions = {d: set() for d in levels}
    recovered = False
    for c, d in product(rows_of_sum(2), rows_of_sum(4)):
        candidate = blocks(c, d)
        projected = {}
        for length in levels:
            pair = tuple(compress(r, length) for r in candidate)
            if length == 10:
                assert pair == target10
            if not spectrum_ok(pair):
                break
            projected[length] = pair
            passed[length] += 1
        else:
            recovered |= candidate == rows
            for length, pair in projected.items():
                extensions[length].add(pair)
    assert recovered and target20 in extensions[20]
    print("length, assignments passing cumulative filters, distinct projections of full survivors")
    for length in levels:
        print(length, passed[length], len(extensions[length]))
    return extensions


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the certificate assertions execute.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true")
    args = parser.parse_args()
    literal = tuple(map(decode, BITS))
    certificate(literal)
    assert blocks(U, V) == literal
    for v in range(2, 261, 2):
        pairs = representations(v)
        if len(pairs) > 1:
            print("arithmetic possibilities", v, pairs)
    if args.search:
        lift_search(literal)
