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

from spectral import analyze

from itertools import combinations, product

grid=list(product(range(3),repeat=2))
for _ in range(200):
    a=rng.sample(grid,rng.choice([2,3,4]))
    b=rng.sample(grid,len(a))
    def residues(u,v):
        return sorted(sum((i-j)*t for i,j,t in zip(u,v,x))%3 for x in a)
    expected=all(residues(u,v)==[0,1,2] for u,v in combinations(b,2))
    encoded=[tuple(spell(x) for x in pt) for pt in a]
    result=analyze(3,2,a,b)
    assert result==analyze(3,2,encoded,b)
    assert result["spectral"]==expected
