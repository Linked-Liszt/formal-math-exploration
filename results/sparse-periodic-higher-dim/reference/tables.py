"""Transport a tabulated support by a genuine affine group automorphism.
Lookup takes a Group, distinct canonical residue tuples and an integral folded-lag count.
"""
if __package__:
    from .scalars import integer
else:
    from scalars import integer
import csv
from functools import cache
from itertools import product
from math import prod
from pathlib import Path

@cache
def _rows(ns,k,D):
    root=Path(__file__).resolve().parents[1]
    found={}
    for file in ('prime.csv','small.csv'):
        with (root/file).open() as f:
            for r in csv.DictReader(f):
                if file=='prime.csv':
                    group=(int(r['p']),)*int(r['d'])
                    s=tuple(map(int,r['sites'].split()))
                else:
                    group=tuple(map(int,r['group'].split('x')))
                    s=tuple(map(int,r['sites'].split(',')))
                if group==ns and len(s)==k and int(r['D'])==D:
                    old=found.setdefault(s,{})
                    old.update({key:v for key,v in r.items() if key.endswith(('_known','_sites')) and v not in ('?','-')})
    return found


def lookup(g,s,D):
    s = g.check(s)
    D = integer(D, "lag count")
    options=_rows(g.ns,len(s),D)
    if not options:
        return {}
    pts=list(g.points())
    idx={x:i for i,x in enumerate(pts)}
    targets=[tuple(g.minus(x,a) for x in s) for a in s]
    orders=[[x for x in pts if all(n*v%m==0 for v,m in zip(x,g.ns))] for n in g.ns]
    for cols in product(*orders):
        def act(x):
            return tuple(sum(a*v[j] for a,v in zip(x,cols))%n for j,n in enumerate(g.ns))
        # A lexicographically first representative in either census contains 0.
        for t in targets:
            key=tuple(sorted(idx[act(x)] for x in t))
            if key in options and len({act(x) for x in pts})==len(pts):
                return options[key]
    return {}
