"""Exact global determinantal systems, rational Groebner solving and real root isolation.
Usage: python3 diagonal.py path/to/scratch (msolve and PARI/GP on PATH). No branch centres needed.
"""
from functools import cache
from itertools import combinations
from pathlib import Path
from random import Random
import ast
import json
import subprocess
import sys


def system(a, k):
    # Keep a fixed, fully observed k-square corner in every minor.
    n = len(a)
    rows = tuple(range(k))
    cols = tuple(range(n-k, n))

    @cache
    def minor(r, c):
        if not r:
            return {0: 1}
        terms = {}
        for pos, j in enumerate(c):
            diag = r[0] == j
            factor = (-1)**pos * (1 if diag else a[r[0]][j])
            for mask, value in minor(r[1:], c[:pos]+c[pos+1:]).items():
                key = mask | (1 << j if diag else 0)
                terms[key] = terms.get(key, 0) + value*factor
        return {m: v for m, v in terms.items() if v}

    assert minor(rows, cols).keys() == {0}
    equations = []
    variables = [f'x{i}' for i in range(n)]
    width = n-2*k+1
    for r in combinations(range(k, n), width):
        for c in combinations(range(n-k), width):
            terms = minor(rows+r, cols+c)
            equations.append(''.join('*'.join([f'{v:+d}'] +
                [x for j, x in enumerate(variables) if mask >> j & 1])
                for mask, v in terms.items()).lstrip('+'))
    return ','.join(variables)+'\n0\n'+',\n'.join(equations)+'\n'


def solve(a, k, dest, expected, label):
    infile = dest / f'{label}.in'
    outfile = infile.with_suffix('.out')
    infile.write_text(system(a, k))
    subprocess.run(['msolve', '-t', '1', '-l', '2', '-P', '2',
                    '-f', str(infile), '-o', str(outfile)], check=True)
    status, data = ast.literal_eval(outfile.read_text().strip().rstrip(':'))
    field, n, length, names, linear, parametrization = data
    assert status == field == 0 and n == len(a)
    assert names == [f'x{i}' for i in range(n)] and linear == [0]*(n-1)+[1]
    (degree, coeff), (_, denominator), numerators = parametrization[1]
    assert length == degree == expected[0] and len(numerators) == n-1
    gp = f"f=Polrev({coeff});d=Polrev({denominator});"
    gp += 'print([poldegree(f),poldegree(gcd(f,deriv(f))),poldegree(gcd(f,d)),polsturm(f)])\n'
    if label == 'order9':
        gp += 'print([polsturm(f,[3,4]),polsturm(f,[15,16])])\n'
    counted = subprocess.run(['gp','-fq'], input=gp, text=True,
                             capture_output=True, check=True)
    lines = counted.stdout.splitlines()
    summary = ast.literal_eval(lines[0])
    if label == 'order9':
        assert ast.literal_eval(lines[1]) == [1,1]
    assert summary == [length, 0, 0, expected[1]], summary
    print(f'{label}: length {length}, squarefree separating polynomial, {summary[3]} real')


if __name__ == '__main__':
    dest = Path(sys.argv[1])
    dest.mkdir(parents=True, exist_ok=True)
    # Twice the BBS array. Free diagonals are correspondingly twice their originals.
    solve([[0,-3,-2,2],[-10,0,2,-4],[-4,2,0,-2],[2,-2,-2,0]], 2, dest, (2,0), 'order4')
    array = json.loads((Path(__file__).resolve().parents[1]/'diagonal-fibre.json').read_text())
    solve(array['matrix'], 3, dest, (42,2), 'order9')
    if '--seeds' in sys.argv[2:]:
        counts = [18,12,8,16,12,18,16,14,10,18,12,14,8,12,14,16]
        for seed, expected in enumerate(counts):
            rng = Random(seed)
            matrix = [[rng.randrange(-5,6) if i!=j else 0 for j in range(9)]
                      for i in range(9)]
            solve(matrix, 3, dest, (42,expected), f'seed{seed}')
