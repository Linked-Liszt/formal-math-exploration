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

from reference.branches import lift_branch

P=sp.eye(2).col_join(sp.eye(2))
for _ in range(200):
    x,y=rng.randint(-10,10),rng.randint(-10,10)
    u=sp.Matrix([x,y])
    shift=rng.choice([0,0,1])
    for v in (y+shift,spell(y+shift)):
        got=lift_branch(P,u,sp.Matrix([sp.I*x,sp.I*v]))
        # Independent fit by the two possible signs after removing i.
        ok=any((x,y)==(s*x,s*(y+shift)) for s in (-1,1))
        assert (got==u) if ok else (got is None)
