"""Exact order-four incidence control and a unit-height three-source pyramid."""
from itertools import permutations, product, combinations
from pathlib import Path
import json
from math import gcd
from collections import Counter

def main():
    axes=set(range(4))
    survived=[]
    for perm in permutations(range(4)):
        if any(i==j for i,j in enumerate(perm)):continue
        graph=[{i} for i in range(4)]
        for i,j in enumerate(perm):
            u,v=axes-{i,j}
            old=[c for c in graph if u in c or v in c]
            graph=[c for c in graph if c not in old]+[set.union(*old)]
        if len(graph)>1:survived.append(perm)
    assert len(survived)==3 and all(all(p[p[i]]==i for i in axes) for p in survived)
    # Exhaustive homogeneous representatives; after normalizing l_i positive,
    # verify the two linear identities used in the chart dichotomy.
    minus=[[1-2*(i==j) for i in range(4)] for j in range(4)]
    assert list(map(sum,zip(*minus)))==[2]*4
    for sign in (-1,1):
        reps=[(1,*p) for p in product((-1,1),repeat=3) if p[0]*p[1]*p[2]==sign]
        assert all(sum(v[i]*v[j] for v in reps)==4*(i==j) for i in axes for j in axes)
    # Six base vertices and a common apex. At height 0 enumerate the actual hull.
    w=json.loads((Path(__file__).resolve().parents[1]/'seven-point-xrays/three.json').read_text())
    from verify import area
    V=w['red']+w['blue']
    edges=[(a,b) for a,b in permutations(V,2) if all(area(a,b,c)>=0 for c in V)]
    base={(x,y,0) for x in range(7,106) for y in range(8,121)
          if all(area(a,b,(x,y))>=0 for a,b in edges)}
    sets=[(base-{(*p,0) for p in w[k]})|{(0,0,1)} for k in ('red','blue')]
    assert all(len(F)==88 for F in sets) and len(sets[0]^sets[1])==6
    for x,y in w['sources']:
        def rays(F):
            c=Counter()
            for a,b,d in F:
                v=(a-x,b-y,d)
                g=gcd(*v)
                c[tuple(i//g for i in v)]+=1
            return c
        assert rays(sets[0])==rays(sets[1])
    print('three double transpositions, sign identities and two 88-site pyramids verified')
if __name__=='__main__':main()
