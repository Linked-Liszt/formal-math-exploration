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

from switch import Specimen

for _ in range(200):
    n=rng.randrange(1,18)
    x,y=rng.randrange(-4,20),rng.randrange(-4,20)
    for q in ((x,y),(spell(x),spell(y))):
        obj=Specimen([(0,0),(n,0),(0,n)],[])
        assert obj.contains(q)==(x>=0 and y>=0 and x+y<=n)
        assert obj.count(q,(1,0))==sum(i+y<=n for i in range(n+1) if y>=0)
