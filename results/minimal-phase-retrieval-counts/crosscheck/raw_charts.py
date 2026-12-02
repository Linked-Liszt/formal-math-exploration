"""Eliminate x^T P_j y=0 from the JSON entries on nine leading-index charts."""
import json
import subprocess
from itertools import product
from pathlib import Path

import sympy as s

data = Path(__file__).resolve().parents[1]
matrices = [s.Matrix(m) for m in json.loads((data/'projections.json').read_text())]
names = s.symbols('a0:3 b0:3 c0:3 d0:3')
inverse = s.Symbol('v')

def column(r, a, b):
    # With p_r nonzero, complex scaling of the WHOLE packed vector by
    # 1/p_r sets its holomorphic leading coordinate to one. Its conjugate
    # copy after scaling has a free, necessarily nonzero, leading coordinate.
    hol = list(a[:r])+[1]+[0]*(2-r)
    bar = list(b[:r+1])+[0]*(2-r)
    return s.Matrix([u+w for u,w in zip(hol,bar)] +
                    [(u-w)/s.I for u,w in zip(hol,bar)])

def singular_poly(expr):
    return str(s.expand(expr)).replace('**','^').replace('I','ii')

for r,h in product(range(3),repeat=2):
    x = column(r,names[:3],names[3:6])
    y = column(h,names[6:9],names[9:])
    equations = [singular_poly((x.T*p*y)[0]) for p in matrices]
    unit = singular_poly(inverse*names[3+r]*names[9+h]-1)
    code = ['ring R=(0,ii),('+','.join(map(str,(*names,inverse)))+'),dp;',
            'minpoly=ii^2+1;',
            'ideal F='+','.join(equations+[unit])+';', 'reduce(1,std(F));']
    if r==h==2:
        code += ['ideal D='+','.join(equations[:9]+[unit,'a1','b1','c1','d1'])+';', 'reduce(1,std(D));']
    out = subprocess.run(['Singular','-q'],input='\n'.join(code+['quit;']),text=True,
                         capture_output=True,check=True)
    assert out.stdout.split()==(['0','1'] if r==h==2 else ['0']),out.stdout
print('All nine raw JSON bilinear chart ideals are unit; sparse deletion chart (2,2) is proper.')
