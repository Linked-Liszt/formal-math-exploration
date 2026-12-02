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
from rainbow import DipSet, Scan

for _ in range(200):
    c=Fraction(rng.randrange(5,50),rng.randrange(3,30))
    e=c*4
    scale=rng.randrange(1,18)
    for constant,x,energy in ((c,scale,e),(spell(c),spell(scale),spell(e))):
        scan=Scan((e/2,e*2),(x,0,0),(1,0,0),(0,1),constant=constant,
                  keep=lambda f:f==(4,0,0))
        assert scan.dips(energy).whole
        assert not scan.dips(e*3/2).whole
        assert {i.lo for i in scan.invert(DipSet(whole=True),True)} == {e,float(e)}

# e(t)=c*4/|cos(t)| has two interior roots precisely above its minimum
# in this half-turn. Compare multiplicity and angle against acos independently.
from math import acos, pi
for _ in range(200):
    c=Fraction(rng.randrange(1,12),rng.randrange(2,20))
    ratio=Fraction(rng.randrange(5,20),10)
    query=4*c*ratio
    expected=() if ratio<1 else (0.,) if ratio==1 else (-acos(1/ratio),acos(1/ratio))
    records=[]
    for energy in (query,spell(query)):
        scan=Scan((c,8*c),(0,0,1),(1,0,0),(-pi/2,pi/2),constant=c,
                  keep=lambda f:f==(4,0,0))
        records.append(scan.dips(energy))
        hits=records[-1].angles
        assert len(hits)==len(expected) and all(abs(x-y)<1e-12 for x,y in zip(hits,expected))
    assert records[0]==records[1]
