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

from reference.recovery import analyze_frame
from reference.designs import pinhole

for i in range(3):
    rows=sp.eye(2).col_join(sp.Matrix([[zero,0]]))
    order=[(j+i)%3 for j in range(3)]
    r=pinhole(rows[order,:],[1,2,4])
    assert (r.generic,r.uniform)==(False,False)

for _ in range(200):
    v=rng.randint(-40,40)
    result=analyze_frame(sp.Matrix([[v]]),solver=False)
    assert result==analyze_frame(sp.Matrix([[spell(v)]]),solver=False)
    assert result.uniform==result.generic==(v!=0)
