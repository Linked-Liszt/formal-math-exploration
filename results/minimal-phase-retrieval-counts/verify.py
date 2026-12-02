"""Run from the project tools environment with Singular on PATH and SymPy installed."""
import json
import subprocess
import sys
import unittest
from itertools import combinations
from pathlib import Path

import sympy as s

import vinzant
import check_lift

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'reference'))
from retrieval import paulis
from test_retrieval import TestRetrieval


def singular(script, expected):
    run = subprocess.run(['Singular','-q',str(HERE/script)], capture_output=True,
                         text=True, check=True)
    if run.stdout.split() != expected.split():
        raise RuntimeError(run.stdout + run.stderr)


def check_projection_data():
    # Independently extract the polynomial system from the stored arrays.
    data = [s.Matrix(a) for a in json.loads((HERE/'projections.json').read_text())]
    hankel_rows = []
    for a in data:
        assert a*a == a == a.T and a.trace() == 3
        m = 2*a-s.eye(6)
        w = m[:3,:3] - s.I*m[3:,:3]
        assert w == w.T and m[:3,3:] == m[3:,:3] and m[3:,3:] == -m[:3,:3]
        u = [w[0,0],w[0,1],w[0,2],w[1,2],w[2,2]]
        assert all(w[i,j] == u[i+j] for i in range(3) for j in range(3))
        assert s.re(u[1]) == -s.Rational(1,3)
        hankel_rows.append([s.re(z) for z in u]+[-s.im(z) for z in u])
    det = s.Matrix(hankel_rows).det()
    assert det != 0 and sum(data,s.zeros(6)).is_positive_definite
    print('real row determinant:',det)
    singular('projection.sing','0')
    check_lift.check()


def check_pauli_data():
    words = paulis()
    labels = json.loads((HERE/'pauli.json').read_text())
    omitted = [a for w,a in words.items() if w not in labels and w != 'II']
    assert len(set(labels)) == 10 and len(omitted) == 5
    z = s.symbols('z0:6',real=True)
    H = sum((v*m for v,m in zip(z[1:],omitted)),z[0]*s.eye(4))
    t = s.Symbol('t')
    r = sum(v*v for v in z[1:])
    assert (H.charpoly(t).as_expr()-((t-z[0])**2-r)**2).expand() == 0
    assert all((H*words[w]).trace().expand()==0 for w in labels)
    assert all((a*b).trace()==(4 if a==b else 0)
               for a in words.values() for b in words.values())
    # Count all optimal subsets from the proven commutation criterion.
    sets = []
    for subset in combinations([w for w in words if w!='II'],5):
        if all(anticommute(a,b) for a,b in combinations(subset,2)):
            sets.append(subset)
    assert len(sets)==6 and all(not all(anticommute(a,b) for a in f)
           for f in sets for b in words if b!='II' and b not in f)
    print('Clifford characteristic polynomial verified; six optimal Pauli subsets.')


def anticommute(a,b):
    return sum(x!='I' and y!='I' and x!=y for x,y in zip(a,b))%2 == 1


if __name__ == '__main__':
    singular('control.sing','0 0 0 0 1')
    vinzant.check()
    check_projection_data()
    check_pauli_data()
    tests = unittest.defaultTestLoader.loadTestsFromTestCase(TestRetrieval)
    if not unittest.TextTestRunner().run(tests).wasSuccessful():
        raise SystemExit(1)
