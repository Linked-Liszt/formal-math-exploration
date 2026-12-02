"""Exact finite certificates. Run with --extensions for the nine/ten-view lemmas."""
import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, lcm
from time import monotonic


def witnesses():
    dirs = [(1, 0), (0, 1), (1, 1), (1, -1), (2, 1), (1, 2),
            (2, -1), (3, 1), (1, -3), (4, 3)]
    assert all(gcd(a, b) == 1 for a, b in dirs)
    assert all(a*d != b*c for (a, b), (c, d) in combinations(dirs, 2))
    coeff = {(0, 0): 1}
    for k, (a, b) in enumerate(dirs, 1):
        nxt = Counter(coeff)
        for (x, y), v in coeff.items():
            nxt[x+a, y+b] -= v
        coeff = {p: v for p, v in nxt.items() if v}
        if k < 8:
            continue
        assert set(coeff.values()) == {-1, 1}
        f = sorted(p for p in coeff if coeff[p] == 1)
        g = sorted(p for p in coeff if coeff[p] == -1)
        assert set(f).isdisjoint(g) and len(f) == len(g) == {8: 12, 9: 18, 10: 20}[k]
        for u, v in dirs[:k]:
            assert Counter(u*y-v*x for x, y in f) == Counter(u*y-v*x for x, y in g)
        print(f"{k} directions: {len(f)} points per colour")
        if k == 8:
            print("F =", f, "\nG =", g)


def times_linear(coeff, a, b, modulus):
    """Coefficients in increasing U-degree, times a U + b V."""
    return tuple((a*x + b*y) % modulus
                 for x, y in zip((0,) + coeff, coeff + (0,)))


def rank_bound(coeff, columns_degree, prime, modulus):
    """Lower bound on the rational rank for EVERY lift of this residue form."""
    degree = len(coeff)-1
    scale = lcm(*(comb(degree, i) for i in range(degree+1)))
    h = [x*(scale//comb(degree, i)) % modulus for i, x in enumerate(coeff)]
    matrix = [h[i:i+columns_degree+1] for i in range(degree-columns_degree+1)]
    pivots = 0
    while matrix and matrix[0] and modulus > 1:
        unit = next(((i, j) for i, row in enumerate(matrix)
                     for j, x in enumerate(row) if x % prime), None)
        if unit is None:
            matrix = [[x//prime for x in row] for row in matrix]
            modulus //= prime
            continue
        i, j = unit
        pivot = matrix.pop(i)
        inv = pow(pivot[j], -1, modulus)
        matrix = [[(x - row[j]*inv*pivot[l]) % modulus
                   for l, x in enumerate(row) if l != j] for row in matrix]
        pivots += 1
    return pivots


def check_octic():
    ranks = Counter()
    for counts in product(range(5), repeat=4):
        if sum(counts) != 8:
            continue
        coeff = (1,)
        for (a, b), count in zip([(1, 0), (1, 1), (1, 2), (0, 1)], counts):
            for _ in range(count):
                coeff = times_linear(coeff, a, b, 3)
        ranks[rank_bound(coeff, 3, 3, 3), rank_bound(coeff, 4, 3, 3)] += 1
    assert ranks == {(4, 4): 31, (4, 5): 54}
    print("Octic ranks modulo 3:", sorted(ranks.items()))


def normalized_products(counts, modulus):
    """Over Z/2^k, fix one representative in each occupied residue class."""
    forms = {(1,)}
    for (a, b), count in zip([(1, 0), (1, 1), (0, 1)], counts):
        for j in range(count):
            factors = [(a, b)]
            if j:
                factors = ([(1, t) for t in range(b, modulus, 2)] if a else
                           [(t, 1) for t in range(0, modulus, 2)])
            forms = {times_linear(f, u, v, modulus) for f in forms for u, v in factors}
    return forms


def primitive_quadratics(modulus):
    # One coefficient is a unit. Normalize the first such coefficient to one.
    for i in range(3):
        choices = [range(0, modulus, 2)]*i + [(1,)] + [range(modulus)]*(2-i)
        yield from product(*choices)


def extension_case(degree, counts, quadratic, targets, limit):
    bad = None
    for k in range(1, limit+1):
        modulus = 2**k
        previous = modulus//2
        quotients = primitive_quadratics(modulus) if quadratic else [(1,)]
        lifts = {}
        for q in quotients:
            lifts.setdefault(tuple(x % previous for x in q), []).append(q)
        remaining = {}
        tested = 0
        for f in normalized_products(counts, modulus):
            parent = tuple(x % previous for x in f)
            for key in (lifts if bad is None else bad.get(parent, ())):
                for q in lifts[key]:
                    g = f
                    if quadratic:
                        a, b, c = q
                        g = tuple(a*x+b*y+c*z for x, y, z in
                                  zip(f+(0, 0), (0,)+f+(0,), (0, 0)+f))
                    assert len(g) == degree+1
                    tested += 1
                    if any(rank_bound(g, d, 2, modulus) < r for d, r in targets):
                        remaining.setdefault(f, set()).add(q)
        if not remaining:
            print(f"degree {degree}, profile {counts}, modulus {modulus}, "
                  f"{tested} final lifts: passed", flush=True)
            return
        bad = remaining
    raise AssertionError((degree, counts, len(bad)))


def extensions():
    for degree, factors, targets, limit in [
            (9, 9, [(4, 5)], 4),
            (10, 10, [(3, 4), (4, 5), (5, 5)], 5),
            (11, 11, [(3, 4)], 2),
            (12, 10, [(3, 4)], 4)]:
        for cs in combinations_with_replacement(range(factors//2+1), 3):
            if sum(cs) == factors:
                extension_case(degree, cs[::-1], degree != factors, targets, limit)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extensions", action="store_true")
    args = parser.parse_args()
    start = monotonic()
    witnesses()
    check_octic()
    if args.extensions:
        extensions()
    print(f"elapsed {monotonic()-start:.3f}s")
