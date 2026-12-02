"""Exact Gaussian-integer certificates. Python 3.8+ standard library; expected memory below 50 MB."""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product

ZERO, ONE = (0, 0), (1, 0)
PROBES = {
    4: [(1, 0), (1, 0), (0, 1), (1, 1)],
    5: [(1, 0), (1, 1), (2, -1), (0, 1), (-1, 2)],
    6: [(1, 0), (1, 1), (2, -1), (0, 1), (-1, 2), (1, -2)],
}


def add(z, w):
    return z[0]+w[0], z[1]+w[1]


def neg(z):
    return -z[0], -z[1]


def conj(z):
    return z[0], -z[1]


def mul(z, w):
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c


def exact_div(z, w):
    a, b = mul(z, conj(w))
    norm = w[0]**2+w[1]**2
    x, r = divmod(a, norm)
    y, s = divmod(b, norm)
    if r or s:
        raise ArithmeticError("inexact Gaussian division")
    return x, y


def determinant(matrix):
    """Bareiss elimination over Z[i], including pivoting."""
    a = [row[:] for row in matrix]
    n = len(a)
    prev, sign = ONE, 1
    for k in range(n-1):
        r = next((r for r in range(k, n) if a[r][k] != ZERO), None)
        if r is None:
            return ZERO
        if r != k:
            a[r], a[k] = a[k], a[r]
            sign *= -1
        pivot = a[k][k]
        for r in range(k+1, n):
            factor = a[r][k]
            for j in range(k+1, n):
                num = add(mul(pivot, a[r][j]), neg(mul(factor, a[k][j])))
                a[r][j] = exact_div(num, prev)
        prev = pivot
    return mul((sign, 0), a[-1][-1])


def kernel_forms(probe, m):
    """Cramer's rule gives integral linear forms for every entry of H."""
    n = len(probe)
    entries, weights = {}, []
    for lag in range(n):
        rows = [[mul(probe[(j+lag-s)%n], conj(probe[(j-s)%n]))
                 for j in range(n)] for s in range(m)]
        for pivots in combinations(range(n), m):
            square = [[row[j] for j in pivots] for row in rows]
            det = determinant(square)
            if det != ZERO:
                break
        else:
            raise ValueError("lag matrix lacks full row rank")
        forms = [[] for j in range(n)]
        for free in sorted(set(range(n))-set(pivots)):
            index = len(weights)
            weights.append(lag)
            forms[free].append((index, det))
            for pos, j in enumerate(pivots):
                repl = [row.copy() for row in square]
                for k in range(m):
                    repl[k][pos] = neg(rows[k][free])
                coeff = determinant(repl)
                if coeff != ZERO:
                    forms[j].append((index, coeff))
        # Check each lifted basis column against every original lag equation.
        for row in rows:
            residual = defaultdict(lambda: ZERO)
            for a, form in zip(row, forms):
                for index, coeff in form:
                    residual[index] = add(residual[index], mul(a, coeff))
            if any(v != ZERO for v in residual.values()):
                raise ArithmeticError("incorrect kernel basis")
        for j, form in enumerate(forms):
            entries[(j+lag)%n, j] = form
    return entries, weights


def minors(entries, n):
    triples = list(combinations(range(n), 3))
    for rows, cols in product(triples, repeat=2):
        poly = defaultdict(lambda: ZERO)
        for p in permutations(range(3)):
            sign = (-1)**sum(i>j for i,j in combinations(p, 2))
            for terms in product(*(entries[i,cols[k]] for i,k in zip(rows,p))):
                (i,a),(j,b),(k,c) = terms
                mon = tuple(sorted((i,j,k)))
                coeff = mul(mul(a,b),c)
                poly[mon] = add(poly[mon], coeff if sign == 1 else neg(coeff))
        yield {k:v for k,v in poly.items() if v != ZERO}


def independent(row, basis):
    """Only a speed heuristic for selecting rows. The final determinants use Z[i]."""
    vec = [(a+10*b)%101 for a,b in row]
    for i in range(len(vec)):
        if vec[i]:
            if i not in basis:
                inv = pow(vec[i], -1, 101)
                basis[i] = [v*inv%101 for v in vec]
                return True
            c = vec[i]
            vec = [(v-c*w)%101 for v,w in zip(vec,basis[i])]
    return False


def check(probe, m, degree):
    n = len(probe)
    entries, weights = kernel_forms(probe, m)
    cols, bases, selected = defaultdict(dict), defaultdict(dict), defaultdict(list)
    for mon in combinations_with_replacement(range(len(weights)), degree):
        block = cols[sum(weights[k] for k in mon)%n]
        block[mon] = len(block)
    for f in minors(entries, n):
        if not f:
            continue
        for extra in combinations_with_replacement(range(len(weights)), degree-3):
            weight = sum(weights[k] for k in extra+next(iter(f)))%n
            block, square = cols[weight], selected[weight]
            if len(square) == len(block):
                continue
            row = [ZERO]*len(block)
            for mon, coeff in f.items():
                row[block[tuple(sorted(mon+extra))]] = coeff
            if independent(row, bases[weight]):
                square.append(row)
    sizes = []
    for key, block in sorted(cols.items()):
        square = selected[key]
        if len(square) != len(block) or determinant(square) == ZERO:
            raise ValueError(f"no certificate for lag weight {key}")
        sizes.append(len(block))
    print(f"N={n}, shifts={list(range(m))}, degree={degree}, "
          f"nonzero square determinants of orders {sizes}")


if __name__ == "__main__":
    for n, probe in PROBES.items():
        check(probe, 3 if n==4 else 4, 5 if n==4 else 3)
