"""Generate integer affine diagonal minors, or write a seeded msolve input."""
from functools import cache
from itertools import combinations
from random import Random
import sys


def array(seed):
    rng = Random(seed)
    return [[0 if i == j else rng.randint(-5, 5) for j in range(9)] for i in range(9)]


class Minors:
    def __init__(self, a):
        self.a = a
        self.constant = cache(self._constant)

    def _constant(self, rows, cols):
        if not rows:
            return 1
        i = rows[0]
        return sum((-1)**k * self.a[i][j] * self.constant(rows[1:], cols[:k] + cols[k+1:])
                   for k, j in enumerate(cols) if self.a[i][j])

    def polynomial(self, rows, cols):
        common = sorted(set(rows) & set(cols))
        terms = {}
        for size in range(len(common) + 1):
            for diag in combinations(common, size):
                rest_r = tuple(i for i in rows if i not in diag)
                rest_c = tuple(i for i in cols if i not in diag)
                parity = sum(rows.index(i) + cols.index(i) for i in diag)
                parity += sum((rows.index(i)-rows.index(j))*(cols.index(i)-cols.index(j)) < 0
                              for i,j in combinations(diag,2))
                coeff = (-1)**parity * self.constant(rest_r, rest_c)
                if coeff:
                    terms[diag] = coeff
        return terms


def formatted(terms):
    return ''.join('*'.join([f'{coeff:+d}', *(f'x{i}' for i in diag)])
                   for diag, coeff in terms.items()).lstrip('+') or '0'


def system(a, characteristic, chart='all'):
    minors = Minors(a)
    variables = [f'x{i}' for i in range(9)]
    rows, cols = tuple(range(6)), tuple(range(3,9))
    pivot = formatted(minors.polynomial(rows,cols))
    if chart == 'schur':
        variables.append('u')
        pairs = [(rows+(i,),cols+(j,)) for i in range(6,9) for j in range(3)]
    else:
        subsets = list(combinations(range(9),7))
        pairs = [(r,c) for r in subsets for c in subsets]
    polys = [formatted(minors.polynomial(r,c)) for r,c in pairs]
    if chart == 'schur':
        # Distribute multiplication by u in the Rabinowitsch equation.
        terms = minors.polynomial(rows,cols)
        polys.append(''.join('*'.join([f'{v:+d}','u',*(f'x{i}' for i in d)])
                             for d,v in terms.items()).lstrip('+')+'-1')
    elif chart == 'boundary':
        polys.append(pivot)
    elif chart != 'all':
        raise ValueError(chart)
    yield ','.join(variables)
    yield str(characteristic)
    yield ',\n'.join(polys)


if __name__ == '__main__':
    print('\n'.join(system(array(int(sys.argv[1])), int(sys.argv[2]), *sys.argv[3:])))
