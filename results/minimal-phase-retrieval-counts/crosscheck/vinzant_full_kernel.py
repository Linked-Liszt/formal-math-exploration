"""Vinzant control, with all 16 Hermitian coordinates initially unconstrained."""
import json
import subprocess
from itertools import combinations
from pathlib import Path

import sympy as s

data = Path(__file__).resolve().parents[1]
H = s.zeros(4)
coords = s.symbols('x0:16',real=True)
for i in range(4):
    H[i,i] = coords[i]
for j,(i,k) in enumerate(combinations(range(4),2)):
    H[i,k] = coords[4+2*j]+s.I*coords[5+2*j]
    H[k,i] = s.conjugate(H[i,k])
frame = [s.Matrix([a+s.I*b for a,b in row])
         for row in json.loads((data/'vinzant.json').read_text())]
L = s.linear_eq_to_matrix([(v.H*H*v)[0].expand() for v in frame],coords)[0]
K = s.Matrix.hstack(*L.nullspace())
assert K.shape==(16,5)
params = s.symbols('u0:5',real=True)
A = H.subs(dict(zip(coords,K*s.Matrix(params))))
indices = list(combinations(range(4),3))
def polynomial(f):
    p = s.Poly(f,*params).clear_denoms()[1]
    return str(p.as_expr()).replace('**','^')

minors = []
for rows in indices:
    for cols in indices:
        det = A.extract(rows,cols).det().expand()
        for f in det.as_real_imag():
            if f!=0:
                minors.append(polynomial(f))
coeff = json.loads((data/'vinzant-poly.json').read_text())
x,y = A[2,3].as_real_imag()
z = s.Symbol('z')
f = s.Poly.from_list(coeff,z)
assert f.degree()==20 and f.count_roots(-s.oo,s.oo)==0
assert list(K[:4,:])==[0]*20
cmd = ['ring r=0,('+','.join(map(str,params))+'),dp;',
       'ideal M='+','.join(minors)+';', 'ideal G=std(M);',
       'reduce('+polynomial(sum(c*x**(20-i)*y**i for i,c in enumerate(coeff)))+',G);',
       'dim(std(M+ideal('+polynomial(y)+')));','quit;']
out = subprocess.run(['Singular','-q'],input='\n'.join(cmd),text=True,
                     capture_output=True,check=True)
assert out.stdout.split()==['0','0'],out.stdout
assert L[4:,:].rank()==7
print('11 equations -> 5 free coordinates; published eliminant and infinity chart passed.')
