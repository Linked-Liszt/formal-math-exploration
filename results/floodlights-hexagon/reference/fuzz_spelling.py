"""Seeded exact-spelling comparisons and small independent decision checks."""
from pathlib import Path
from random import Random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
rng = Random(13007)

from graph import possible
from itertools import combinations

class Mask(int):
    pass


for _ in range(200):
    rows=rng.choices(range(16),k=4)
    a,b=rng.randrange(5),rng.randrange(5)
    oracle=any(sum(bool(m & ~mask) for m in rows)<=a
               for cols in combinations(range(4),b) for mask in [sum(1<<i for i in cols)])
    assert possible(rows,a,b)==possible([Mask(bin(m),2) for m in rows],a,b)==oracle
