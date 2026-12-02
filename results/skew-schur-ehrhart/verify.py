"""Exact census and symbolic sign proofs. Python 3 + python-flint, single process, under 8 GiB."""
import argparse
from bisect import bisect_right
from fractions import Fraction
from functools import cache
from itertools import accumulate, combinations, combinations_with_replacement, permutations
from math import comb, factorial, lcm, prod
from random import Random
from time import monotonic

from flint import fmpz_mat, fmpz_mpoly_ctx, fmpz_poly


def outer(total, cap):
    if total == 0:
        yield ()
    for a in range(1, min(total, cap) + 1):
        for tail in outer(total - a, a):
            yield (a,) + tail


def inner(lam, cap):
    if not lam:
        yield ()
        return
    for a in range(min(lam[0], cap) + 1):
        for tail in inner(lam[1:], a):
            yield (a,) + tail


def normalize(lam, mu):
    # Delete empty rows and columns. After horizontal stretching, each old
    # column becomes a block of n columns, so this commutes with stretching.
    used = sorted({c for a, b in zip(lam, mu) for c in range(b + 1, a + 1)})
    return tuple((bisect_right(used, a), bisect_right(used, b))
                 for a, b in zip(lam, mu) if a > b)


@cache
def h(k, m):
    return comb(m + k - 1, k - 1) if m >= 0 else 0


def count(shape, k, n):
    r = len(shape)
    entries = [h(k, n * (a - b) + j - i)
               for i, (a, _) in enumerate(shape)
               for j, (_, b) in enumerate(shape)]
    return int(fmpz_mat(r, r, entries).det())


def enumerate_tableaux(shape, k, n):
    """Independent cell-by-cell check for small examples only."""
    cells = [(i, j) for i, (a, b) in enumerate(shape) for j in range(n*b+1, n*a+1)]
    entries = {}

    def fill(pos):
        if pos == len(cells):
            return 1
        i, j = cells[pos]
        first = max(entries.get((i, j-1), 1), 1 + entries.get((i-1, j), 0))
        ways = 0
        for value in range(first, k+1):
            entries[i, j] = value
            ways += fill(pos+1)
        entries.pop((i, j), None)
        return ways

    return fill(0)


def difference_degree(values):
    differences = values
    d = -1
    while any(differences):
        d += 1
        differences = [b - a for a, b in zip(differences, differences[1:])]
    return d


def numerator(shape, k):
    bound = len(shape) * (k - 1)
    values = [count(shape, k, n) for n in range(bound + 3)]
    assert values[0] == 1 and values[1] > 0
    d = difference_degree(values)
    assert d <= bound, (shape, k, values)
    coeff = [sum((-1)**j * comb(d+1, j) * values[i-j] for j in range(i+1))
             for i in range(d+1)]
    while coeff[-1] == 0:
        coeff.pop()
    return tuple(coeff)


def variations(seq):
    signs = [x > 0 for x in seq if x]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def positive_roots(coeff):
    # Map x = u/(1-u). Bernstein coefficients on [0,1], scaled to integers.
    d = len(coeff) - 1
    den = [comb(d, i) for i in range(d+1)]
    scale = lcm(*den)
    pending = [[v * (scale // w) for v, w in zip(coeff, den)]]
    found = 0
    while pending:
        row = pending.pop()
        changes = variations(row)
        if changes < 2:
            found += changes
            continue
        # Subdivide at 1/2 by de Casteljau. Each child's coefficients
        # have a common positive factor 2^d versus ordinary averaging.
        left, right = [], []
        while row:
            shift = len(row) - 1
            left.append(row[0] << shift)
            right.append(row[-1] << shift)
            row = [a + b for a, b in zip(row, row[1:])]
        found += int(left[-1] == 0)
        pending.extend((left, right[::-1]))
    return found


@cache
def root_check(coeff):
    p = fmpz_poly(list(coeff))
    squarefree = p // p.gcd(p.derivative())
    a = [int(x) for x in squarefree]
    total = positive_roots(a) + positive_roots([v*(-1)**i for i,v in enumerate(a)])
    assert a[0] != 0
    return total == squarefree.degree()


@cache
def check(shape, k):
    c = numerator(shape, k)
    if not root_check(c):
        raise ValueError(("candidate", shape, k, c))


def height(shape):
    return max((sum(b < c <= a for a, b in shape)
                for c in range(1, max((a for a, _ in shape), default=0)+1)), default=0)


def run(lam, mu, ks):
    shape = normalize(lam, mu)
    minimum = max(1, height(shape))
    cases = 0
    for k in ks:
        if k >= minimum:
            check(shape, k)
            cases += 1
    return cases


def targets():
    # Two-row shapes parameterized by row lengths and overlap, including zero.
    for a in (2, 4, 8, 16, 32):
        for b in (2, 5, 11, 23):
            for overlap in sorted({0, 1, min(a,b)//2, min(a,b)}):
                yield (a+b-overlap, b), (b-overlap, 0), (3, 5, 8, 12)
    # Connected ribbons with equally long rows and one shared column.
    for r in range(3, 8):
        for width in (2, 3, 5, 9):
            mu = tuple(i*(width-1) for i in reversed(range(r)))
            yield tuple(x+width for x in mu), mu, (3, 5, 8)
    # Irregular connected shapes. Construct upward from the last row.
    rng = Random(271828)
    for trial in range(1500):
        r = rng.randint(3, 8)
        widths = [rng.choice((1, 2, 3, 5, 8, 13, 21)) for _ in range(r)]
        left = [0] * r
        for i in reversed(range(r-1)):
            overlap = rng.randint(1, min(widths[i:i+2]))
            left[i] = left[i+1] + widths[i+1] - overlap
        lam = tuple(b+w for b, w in zip(left, widths))
        hmax = height(tuple(zip(lam, left)))
        yield lam, tuple(left), (hmax + trial % 9,)
    # Large alphabets for narrow, irregular connected shapes.
    for lam, mu in [((3, 2), (1, 0)), ((5, 4, 2), (2, 1, 0)),
                    ((6, 4, 3), (3, 1, 0))]:
        yield lam, mu, (16, 24, 32)
    # Thick diagonal bands, outer and inner staircases.
    for r in range(3, 8):
        for step in (1, 2, 4):
            mu = tuple(i*step for i in reversed(range(r)))
            for width in (step+2, 2*step+2):
                yield tuple(x+width for x in mu), mu, (4, 6, 9)




def endpoint_patterns(rows):
    """Ranks of endpoints. All ranks occur and consecutive rows overlap."""
    for number in range(2, 2*rows + 1):
        partitions = [v[::-1] for v in combinations_with_replacement(range(number), rows)]
        ranks = set(range(number))
        for lam in partitions:
            for mu in partitions:
                if set(lam + mu) != ranks:
                    continue
                if all(a > b for a, b in zip(lam, mu)) and all(
                    a > b for a, b in zip(lam[1:], mu[:-1])
                ):
                    yield lam, mu


def family_polynomial(lam, mu, k):
    """Universal numerator in one variable per positive endpoint gap, scaled
    by ((k-1)!)^rows. Use eventual polynomial entries (see PROOF.md)."""
    rows = len(lam)
    ctx = fmpz_mpoly_ctx.get(tuple(f"g{i}" for i in range(max(lam))))
    ends = [0, *accumulate(1 + x for x in ctx.gens())]
    signs = [(p, (-1)**sum(a > b for a, b in combinations(p, 2)))
             for p in permutations(range(rows))]
    bound = rows * (k - 1)
    values = []
    for n in range(bound + 1):
        entries = []
        for i, a in enumerate(lam):
            row = []
            for j, b in enumerate(mu):
                if a < b or (a == b and j < i):
                    row.append(0)
                else:
                    m = n*(ends[a] - ends[b]) + j - i
                    row.append(prod(m + h for h in range(1, k)))
            entries.append(row)
        values.append(ctx.constant(0) + sum(
            s * prod(entries[i][p[i]] for i in range(rows)) for p, s in signs
        ))
    d = difference_degree(values)
    pol = [sum((-1)**j * comb(d+1, j) * values[i-j] for j in range(i+1))
           for i in range(d+1)]
    # Compare two specializations to literal (including small-n) determinants.
    scale = factorial(k-1)**rows
    for point in [(0,)*len(ctx.gens()), tuple(range(1, len(ctx.gens())+1))]:
        marks = [0, *accumulate(1+v for v in point)]
        exact = numerator(tuple((marks[a], marks[b]) for a, b in zip(lam, mu)), k)
        # Positive gaps preserve the dimension of a marked order polytope.
        assert len(exact) <= len(pol)
        assert tuple(int(p(*point)) for p in pol) == tuple(
            scale * (exact[i] if i < len(exact) else 0) for i in range(len(pol)))
    return ctx, pol


@cache
def sign_grid(degree):
    points = sorted({-Fraction(m, 16) * Fraction(2)**e
                     for m in range(16, 32) for e in range(-30, 31)} | {0})
    return [tuple(t.numerator**i * t.denominator**(degree-i)
                  for i in range(degree+1)) for t in points]


def certified_on_orthant(pol):
    while not pol[-1]:
        pol.pop()
    degree = len(pol) - 1
    if degree <= 1:
        return True
    terms = [p.to_dict() for p in pol]
    powers = sorted(set().union(*terms))
    assert all(i == 0 for i in powers[0])  # constant term first
    columns = [[int(t.get(m, 0)) for t in terms] for m in powers]
    last, length = 0, 0
    for weights in sign_grid(degree):
        constant = sum(a*b for a, b in zip(columns[0], weights))
        sign = (constant > 0) - (constant < 0)
        if sign == 0 or sign == last:
            continue
        if all(sign * sum(a*b for a, b in zip(col, weights)) >= 0 for col in columns[1:]):
            last, length = sign, length + 1
            if length == degree:
                return True
    return False


def certify_pattern(lam, mu, k):
    ctx, base = family_polynomial(lam, mu, k)
    # A positive v represents an arbitrary integer gap >= v.
    # A negative -v represents the singleton {v}.
    pending = [(1,) * len(ctx.gens())]
    leaves = 0
    while pending:
        box = pending.pop()
        args = [g+v-1 if v > 0 else ctx.constant(-v-1)
                for g, v in zip(ctx.gens(), box)]
        if certified_on_orthant([p.compose(*args) for p in base]):
            leaves += 1
            continue
        choices = [(v, i) for i, v in enumerate(box) if v > 0]
        if not choices or min(choices)[0] > 10:
            raise ValueError(("no uniform certificate", lam, mu, k, box))
        v, i = min(choices)
        pending.extend(box[:i] + (w,) + box[i+1:] for w in (-v, v+1))
    return leaves


def symbolic_proofs():
    for rows, alphabets in [(2, range(3, 13)), (3, range(3, 6)), (4, (3, 4)), (5, (3,))]:
        for k in alphabets:
            patterns = leaves = 0
            for lam, mu in endpoint_patterns(rows):
                if height(tuple(zip(lam, mu))) <= k:
                    leaves += certify_pattern(lam, mu, k)
                    patterns += 1
            print("symbolic", rows, k, "patterns", patterns, "boxes", leaves, flush=True)


def census(start):
    example = ((3, 1), (2, 0))
    for shape, k in [(example, 3), (((4, 2), (2, 0)), 2), (((2, 1), (2, 0), (1, 0)), 2)]:
        for n in range(4):
            assert enumerate_tableaux(shape, k, n) == count(shape, k, n)
    assert numerator(example, 3) == (1, 16, 22, 3)
    assert all(4*count(example, 3, n) == (n+1)**2*(7*n*n+10*n+4) for n in range(11))
    assert root_check((1, 2, 1)) and root_check((1, 0, -1))
    assert not root_check((1, 0, 1))
    root_check.cache_clear()
    total = 0
    for size in range(19):
        cases = sum(run(lam, mu, range(1, 9))
                    for lam in outer(size, size) for mu in inner(lam, size))
        total += cases
        print(size, cases, check.cache_info().currsize, round(monotonic()-start, 1), flush=True)
    print("census triples", total)
    print("target triples (with repetitions)", sum(run(*case) for case in targets()))
    print("distinct normalized triples", check.cache_info().currsize,
          "distinct numerators", root_check.cache_info().currsize,
          "elapsed seconds", round(monotonic()-start, 1))

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=["search", "proof"])
    mode = parser.parse_args().only
    start = monotonic()
    if mode != "proof":
        census(start)
    if mode != "search":
        symbolic_proofs()
    print("total seconds", round(monotonic() - start, 1))
