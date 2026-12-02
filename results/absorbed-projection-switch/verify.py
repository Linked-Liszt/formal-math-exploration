"""Exact checks. Run with uv run --with python-flint python verify.py.
All-base search through width 13; test the surviving factors at width 14.
Uses < 300 MB. All polynomial coefficient arrays are in increasing degree.
"""

from collections import defaultdict
from functools import cache
from itertools import product
from time import monotonic
from flint import fmpz_poly as Poly, fmpq_poly as QPoly


def changes(values):
    signs = [x > 0 for x in values if x]
    return sum(a != b for a, b in zip(signs, signs[1:]))


@cache
def physical(f):
    # Sturm at 1 and +infinity, for irreducibles other than X-1.
    if f == (-1, 1):
        return False
    a = QPoly(list(f))
    b = a.derivative()
    seq = [a]
    while b:
        seq.append(b)
        a, b = b, -(a % b)
    return changes([s(1) for s in seq]) > changes(
        [s.leading_coefficient() for s in seq]
    )


def coeffs(p):
    return tuple(map(int, p.coeffs()))


def possibilities(n):
    # Normalize sign and trim ends. Skip reversal eigenvectors: they
    # cannot themselves witness absence of a symmetric/antisymmetric move.
    for mid in product((-1, 0, 1), repeat=n - 2):
        for end in (-1, 1):
            d = (1, *mid, end)
            rev = d[::-1]
            if d >= tuple(end * t for t in rev):
                continue
            g = Poly(list(d)).gcd(Poly(list(rev)))
            for f, _ in g.factor()[1]:
                if physical(coeffs(f)):
                    yield coeffs(f)


def classes(n, modulus):
    # Evaluate all subset sums of powers modulo the monic kernel generator.
    g = Poly(list(modulus))
    x = Poly([0, 1])
    power = Poly([1])
    residues = [(0,) * (len(modulus) - 1)]
    for _ in range(n):
        w = [int(power[i]) for i in range(len(modulus) - 1)]
        residues += [tuple(a + b for a, b in zip(r, w)) for r in residues]
        power = (power * x) % g
    groups = defaultdict(list)
    for bits, r in enumerate(residues):
        groups[r].append(bits)
    return groups


def symmetric(a, b):
    lo = ((a ^ b) & -(a ^ b)).bit_length() - 1
    hi = (a ^ b).bit_length()
    d = [((a >> j) & 1) - ((b >> j) & 1) for j in range(lo, hi)]
    return d == d[::-1] or d == [-v for v in reversed(d)]


def first_bad(n, modulus):
    for group in classes(n, modulus).values():
        if len(group) > 1:
            for a in group:
                if all(b == a or not symmetric(a, b) for b in group):
                    return a, group


def word(a, n):
    return format(a, f"0{n}b")[::-1]


QUARTIC = (1, -1, -1, -1, 1)


def main():
    known = set()
    first = {}
    for n in range(2, 15):
        start = monotonic()
        if n <= 13:
            known.update(possibilities(n))
        for f in sorted(known - first.keys()):
            q, r = Poly(list(f)), Poly(list(reversed(f)))
            g = q * (r // q.gcd(r))
            g *= g.leading_coefficient()  # monic: the endpoints are units
            bad = first_bad(n, coeffs(g))
            if bad:
                first[f] = n
                a, group = bad
                print("first", f, n, word(a, n), [word(b, n) for b in group])
        print(
            "width",
            n,
            "candidate factors",
            len(known),
            "seconds",
            round(monotonic() - start, 2),
            flush=True,
        )
    assert first == {
        (1, 0, -1, -2, -1, 0, 1): 12,
        (1, 0, -1, -1, -1, 0, 1): 12,
        (1, 0, 0, -1, -1, -1, 0, 0, 1): 12,
        QUARTIC: 13,
        (1, -1, -1, 1, -1, -1, 1): 13,
        (1, -1, 1, -2, 1, -2, 1, -1, 1): 13,
        (1, -1, 0, -1, 0, -1, 1): 14,
        (1, 0, 0, -1, 0, -1, 0, -1, 0, 0, 1): 14,
    }
    assert set(first) == known
    for r, group in classes(13, QUARTIC).items():
        words = sorted(word(b, 13) for b in group)
        if "0111101111010" in words:
            assert words == ["0111101111010", "1001100000001"]
            assert r == (-56, 25, 70, 98)
            assert not symmetric(*group)
            print("lead fiber confirmed", r, words)
            break
    else:
        raise AssertionError("missing row")


if __name__ == "__main__":
    main()
