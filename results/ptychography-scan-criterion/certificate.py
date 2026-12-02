"""Homogeneous modular certificates, specialized after conjugation. Run with python-flint."""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product

from flint import nmod_mat

P = 101
ROOT_I = 10
# Entries of w, in the inner-product convention.
WINDOW = [(1, 0), (1, -1), (2, 1), (0, -1), (-1, -2), (1, 2), (2, -3), (3, 1)]


LONG_WINDOW = WINDOW + [(3,2),(-2,1)]
ROBUST_SIX = WINDOW[:5] + [(3,2)]


def kernel(window, scans):
    """RREF free columns lift over the localization at (101,i-10)."""
    n = len(window)
    left = [(a - ROOT_I*b) % P for a, b in window]
    right = [(a + ROOT_I*b) % P for a, b in window]
    weights, forms = [], {}
    for lag in range(n):
        matrix = nmod_mat([[(left[(j+lag-s) % n]*right[(j-s) % n]) % P
                            for j in range(n)] for s in scans], P)
        echelon, rank = matrix.rref()
        if rank != len(scans):
            raise ValueError("certificate requires full row rank")
        pivots = [next(j for j in range(n) if echelon[i, j]) for i in range(rank)]
        for j in range(n):
            forms[(j+lag) % n, j] = []
        for j in sorted(set(range(n)) - set(pivots)):
            v = len(weights)
            weights.append(lag)
            forms[(j+lag) % n, j].append((v, 1))
            for i, k in enumerate(pivots):
                if echelon[i, j]:
                    forms[(k+lag) % n, k].append((v, -int(echelon[i, j])))
    return weights, forms


def cubic_minors(n, forms):
    triples = list(combinations(range(n), 3))
    for rows, cols in product(triples, repeat=2):
        terms = defaultdict(int)
        for perm in permutations(cols):
            sign = (-1)**sum(a > b for a, b in combinations(perm, 2))
            for (i,a), (j,b), (k,c) in product(*(forms[key] for key in zip(rows, perm))):
                terms[tuple(sorted((i,j,k)))] += sign*a*b*c
        yield {m: v % P for m,v in terms.items() if v % P}


def certify(window, scans, degree, report=print):
    n = len(window)
    weights, forms = kernel(window, scans)
    variables = range(len(weights))

    def weight(mon):
        return sum(weights[i] for i in mon) % n

    cols = [dict() for _ in range(n)]
    for mon in combinations_with_replacement(variables, degree):
        block = cols[weight(mon)]
        block[mon] = len(block)
    cubics = [(weight(next(iter(f))), f) for f in cubic_minors(n, forms) if f]
    extras = list(combinations_with_replacement(variables, degree-3))
    for k, block in enumerate(cols):
        pairs = [(f,e) for u,f in cubics for e in extras if (u+weight(e)) % n == k]
        a = nmod_mat(len(pairs), len(block), P)
        for i, (f,e) in enumerate(pairs):
            for mon, val in f.items():
                a[i, block[tuple(sorted(mon+e))]] = val
        rank = a.rank()
        report(f"weight {k}: rank {rank} of {len(block)}")
        if rank != len(block):
            return False
    return True


if __name__ == "__main__":
    for n,m,d in [(7,4,4), (8,5,3)]:
        if not certify(WINDOW[:n], range(m), d):
            raise ArithmeticError("incomplete modular certificate")


def orbit_representatives(n,m):
    """One per common cyclic translation of the scan labels."""
    for t in combinations(range(n),m):
        if t == min(tuple(sorted((s+b)%n for s in t)) for b in range(n)):
            yield t
