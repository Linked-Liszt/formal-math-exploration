"""Recheck Vinzant, Eq. 2 and Fig. 1. Requires SymPy and Singular on PATH."""
import json
import subprocess
from itertools import combinations
from pathlib import Path
import sympy as s

HERE = Path(__file__).resolve().parent


def check():
    frame = json.loads((HERE / 'vinzant.json').read_text())
    coeff = json.loads((HERE / 'vinzant-poly.json').read_text())
    v = s.symbols('h0:12', real=True)
    diagonal = s.symbols('d0:4', real=True)
    H = s.diag(*diagonal)
    for j, (a, b) in enumerate(combinations(range(4), 2)):
        H[a, b] = v[2*j] + s.I*v[2*j+1]
        H[b, a] = s.conjugate(H[a, b])
    equations = []
    for row in frame:
        x = s.Matrix([a+s.I*b for a, b in row])
        equations.append((x.H*H*x)[0].expand())
    # Derive the full Hermitian kernel before applying the archived eliminant.
    variables = diagonal + v
    sol, = s.linsolve(equations, variables)
    if any(sol[:4]) or len(set().union(*(w.free_symbols for w in sol))) != 5:
        raise ValueError('measurements do not give the required five-dimensional zero-diagonal kernel')
    H = H.subs(dict(zip(variables, sol)), simultaneous=True)
    generators = []
    for j in range(4):
        for k in range(j, 4):
            z = H.minor_submatrix(j,k).det().expand()
            generators.extend(p for p in z.as_real_imag() if p != 0)
    free = sorted(H.free_symbols, key=v.index)
    assert len(free) == 5 and v[-1] in free
    def encode(p):
        return str(s.Poly(p, *free).clear_denoms()[1].as_expr()).replace('**', '^')
    f = sum(c*sol[-2]**(20-j)*sol[-1]**j for j,c in enumerate(coeff))
    commands = f"""
ring r=0,({','.join(map(str,free))}),dp;
ideal M={','.join(map(encode,generators))};
ideal G=std(M);
reduce({encode(f)},G)==0;
dim(std(M+ideal({v[-1]})));
quit;
"""
    result = subprocess.run(['Singular','-q'], input=commands, text=True,
                            capture_output=True, check=True)
    if result.stdout.split() != ['1','0']:
        raise ValueError(result.stdout + result.stderr)
    t = s.Symbol('t')
    polynomial = s.Poly.from_list(coeff, t)
    assert polynomial.degree() == 20 and polynomial.count_roots(-s.oo,s.oo) == 0
    print('Vinzant: eliminant membership, origin-only infinity chart, 0 real roots.')


if __name__ == '__main__':
    check()
