"""Independent discrete checks. Python 3 and python-flint. Single process, <1 GiB."""
import csv
import re
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, lcm
from pathlib import Path
from flint import fmpz_mat

base=Path(__file__).resolve().parents[1]


def crystal():
    # Evaluate the integer coefficients of the quadratic intensity in independent
    # real parameters a', a'', b. The only odd coefficient is the a'' b term.
    phases=[(1,0),(0,1),(-1,0),(0,-1)]
    def amplitude(h,k,sites):
        return tuple(map(sum,zip(*(phases[(h*x+k*y)%4] for x,y in sites))))
    A=((0,0),(0,2))
    B=((0,1),(2,0))
    def intensity(h,k,l,A,B):
        x,y=amplitude(h,k,A)
        u,v=amplitude(h,k,B)
        return x*x+y*y,u*u+v*v,2*(x*u+y*v),2*(x*v-y*u)
    for h,k,l in product(range(-8,9),repeat=3):
        assert intensity(h,k,l,A,B)==intensity(-h,-k,-l,A,B)
    assert intensity(0,1,0,A[:1],B)!=intensity(0,-1,0,A[:1],B)
    def centres(S):
        return {(t,u) for t,u in product(range(4),repeat=2)
                if {((t-x)%4,(u-y)%4) for x,y in S}==set(S)}
    assert not centres(A)&centres(B)
    exceptional=0
    grid=list(product(range(4),repeat=2))
    for A in combinations(grid,2):
        CA=centres(A)
        for B in combinations(sorted(set(grid)-set(A)),2):
            if CA&centres(B): continue
            if all(intensity(h,k,0,A,B)[-1]==0 for h,k in grid): exceptional+=1
    assert exceptional==384
    print('4913 reflection indices and 384 labelled four-site exceptions')


def support():
    families=defaultdict(lambda:defaultdict(set))
    all_shapes=set()
    def normalize(S):
        return tuple(sorted((x-min(p[0] for p in S),y-min(p[1] for p in S)) for x,y in S))
    for h,w in [(4,4),(3,5)]:
        grid=list(product(range(h),range(w)))
        # Each hull edge connects two grid points. Intersect every possible
        # choice of their supporting halfplanes, including the original box.
        cuts=set()
        for p,q in combinations(grid,2):
            signed=[(u-p[0])*(q[1]-p[1])-(v-p[1])*(q[0]-p[0]) for u,v in grid]
            for sign in (-1,1): cuts.add(sum(1<<i for i,x in enumerate(signed) if sign*x>=0))
        shapes={(1<<len(grid))-1}
        for cut in cuts: shapes |= {s&cut for s in shapes}
        for mask in shapes:
            S=[p for i,p in enumerate(grid) if mask>>i&1]
            if len(S)<3: continue
            a,b=S[:2]
            if all((u-a[0])*(b[1]-a[1])==(v-a[1])*(b[0]-a[0]) for u,v in S): continue
            all_shapes.add(min(normalize(S),normalize([(-x,-y) for x,y in S])))
    for S in all_shapes:
        d=Counter((x-u,y-v) for x,y in S for u,v in S)
        key=(max(p[0] for p in S)+1,max(p[1] for p in S)+1,len(S))
        families[key][frozenset(d)].add((S,tuple(sorted(d.items()))))
    actual={}
    for key,buckets in families.items():
        actual[key]=(sum(map(len,buckets.values())),len(buckets),
                     sum(len({v for _,v in shapes})>1 for shapes in buckets.values()))
    rows=list(csv.DictReader((base/'support.csv').open()))
    assert actual=={tuple(int(r[x]) for x in ('h','w','k')):
                    tuple(int(r[x]) for x in ('shapes','support_fibres','split_fibres')) for r in rows}
    print('support census',tuple(map(sum,zip(*actual.values()))))


def cone():
    C=list(product((-1,1),repeat=3))
    normals=[n for n in product((-1,0,1),repeat=3) if n>(0,0,0)]
    sources=[tuple(sign*x for x in s) for s in ((4,0,0),(0,4,0),(0,0,4),(4,3,0),(3,0,4),(0,4,3))
             for sign in (1,-1)]
    def ray(s,offset):
        axis=next(i for i,v in enumerate(s) if abs(v)==4)
        offsets=iter(offset)
        d=[-2*v+(0 if i==axis else next(offsets)) for i,v in enumerate(s)]
        # Slice the ray at all crossings of voxel faces. Give any interior
        # seam to the pixel on its positive side.
        times={Q(k-v,u) for v,u in zip(s,d) if u for k in (-1,0,1)}|{Q(0),Q(1)}
        cuts=sorted(t for t in times if 0<=t<=1)
        w=[Q(0)]*8
        for a,b in zip(cuts,cuts[1:]):
            p=[v+(a+b)*u/2 for v,u in zip(s,d)]
            if max(map(abs,p))<=1:
                w[4*(p[0]>=0)+2*(p[1]>=0)+(p[2]>=0)]+=b-a
        mult=lcm(*(v.denominator for v in w))
        r=[int(v*mult) for v in w]
        g=gcd(*r) or 1
        return [x//g for x in r]
    rays={n:[[ray(s,d) for d in product(offsets,repeat=2)] for s in sources]
          for n,offsets in ((2,(-1,1)),(3,(-2,0,2)))}
    score=[]
    for c,n in product(C,normals):
        vals=[]
        for s in sources:
            v=[2*x-y for x,y in zip(s,c)]
            vals.append(Q(sum(i*j for i,j in zip(n,v))**2,sum(i*i for i in n)*sum(j*j for j in v)))
        score.append(vals)
    values=sorted(set(v for row in score for v in row))
    lookup=[[values.index(v) for v in row] for row in score]
    data=list(csv.DictReader((base/'cone.csv').open()))
    assert {int(r['source_mask']) for r in data}==set(range(1,4096)) and len(data)==4095
    for r in data:
        mask=int(r['source_mask'])
        live=[i for i in range(12) if mask>>i&1]
        worst=max(min(row[i] for i in live) for row in lookup)
        assert values[worst]==Q(r['E'])
        for n,blocks in rays.items():
            rows=[row for i in live for row in blocks[i]]
            assert fmpz_mat(rows).rank()==int(r[f'rank{n}'])
            assert sum(not any(col) for col in zip(*rows))==int(r[f'zero_cols{n}'])
            if n==2 and mask in (5,68):
                name='conePoor' if mask==5 else 'coneFull'
                src=(base/'Check.lean').read_text().split('def '+name+' :')[1].split(':=')[1].split('def ')[0]
                assert [int(x) for x in re.findall(r'-?\d+',src)]==sum(rows,[])
    print('4095 scores, 8190 exact ranks and zero-column counts, matching Lean cone entries')


if __name__=='__main__':
    crystal()
    support()
    cone()
