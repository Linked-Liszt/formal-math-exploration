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

from fractions import Fraction
from criteria import decide

for _ in range(200):
    m=rng.randrange(5,450)
    pts=[(j,0) for j in (0,1,2,m)]
    encoded=[tuple(spell(v) for v in pt) for pt in pts]
    answer=decide(pts)
    assert answer==decide(encoded)
    assert Fraction(answer["ratio"])==Fraction(2*(m-1),m)
