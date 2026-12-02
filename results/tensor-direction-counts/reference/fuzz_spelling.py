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

from reference.saxs import saxs

for _ in range(200):
    x,y=rng.randrange(-7,8),rng.randrange(1,10)
    b=rng.choice([(y,-x,0),(1,0,0),(0,0,1)])
    r=saxs(2,(x,y,0),[b])
    assert r==saxs(2,(spell(x),spell(y),spell(0)),[b])
    assert r["rank"]==(3 if x*b[0]+y*b[1]==0 else 0)
