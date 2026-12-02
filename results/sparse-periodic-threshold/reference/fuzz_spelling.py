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

from recovery import inequivalent

for _ in range(200):
    x=rng.choices(range(-2,3),k=4)
    y=x.copy()
    rng.shuffle(y)
    # All weights real and equal energy; global phases reduce to two signs.
    expected=not any(all(y[j]==sign*x[(i+step*j)%4] for j in range(4))
                     for sign in (-1,1) for step in (-1,1) for i in range(4))
    assert inequivalent(x,y)==inequivalent(list(map(spell,x)),y)==expected
