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

from recovery import analyze, equivalent, Group

for amplitude in [1,2,-1]:
    plain=analyze([3],[(0,)],[amplitude])
    assert analyze([3],[(0,)],[spell(amplitude)])==plain

g=Group((2,3))
pts=list(g.points())
for _ in range(200):
    x=dict(zip(pts,rng.choices([-2,-1,1,2],k=6)))
    y=dict(zip(pts,rng.sample(list(x.values()),6)))
    expected=any(all(y[a,b]==sign*x[(u+step*a)%2,(v+step*b)%3] for a,b in pts)
                 for sign in (-1,1) for step in (-1,1) for u,v in pts)
    assert equivalent(g,x,y)==equivalent(g,{j:spell(z) for j,z in x.items()},y)==expected
