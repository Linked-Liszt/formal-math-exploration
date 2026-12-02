"""Seeded exact-spelling comparisons and small independent decision checks."""
from pathlib import Path
from random import Random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
rng = Random(13007)

import sympy as sp

angle = sp.pi/7
zero = sp.sin(angle)**2 + sp.cos(angle)**2 - 1
one = sp.Mul(sp.sqrt(3), sp.Pow(sp.sqrt(3),-1,evaluate=False), evaluate=False)


def spell(x):
    # Keep the arithmetic unevaluated until the tool sees it.
    return sp.Add(zero, sp.Mul(one, sp.Rational(x)*3, sp.Rational(1,3),
                               evaluate=False), evaluate=False)

from retrieval import certify

for _ in range(200):
    a,b = rng.randint(-20,20),rng.randint(-20,20)
    v=sp.Matrix([a,b])
    A=v*v.T
    result=certify([A],"real")
    assert result==certify([A.applyfunc(spell)],"real")
    status,(x,y)=result
    assert status=="collision" and x!=y and x!=-y
    assert (x.T*A*x)[0]==(y.T*A*y)[0]
