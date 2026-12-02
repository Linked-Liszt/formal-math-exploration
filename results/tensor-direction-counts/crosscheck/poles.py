"""Independent certificates by orbit sums of isotropic powers over a finite field."""
import csv
from collections import defaultdict
from itertools import permutations, product, combinations
from pathlib import Path
from math import sqrt, pi, comb

from flint import nmod_mat
import numpy as np
from scipy.special import sph_harm_y
from sympy import sqrt_mod, isprime

ROOT = Path(__file__).resolve().parents[1]
P = 1_000_000_009
assert isprime(P)
I = int(sqrt_mod(-1,P))
S = int(sqrt_mod(3,P))
T = int(sqrt_mod(3*pow(8,-1,P)%P,P))
MENUS = {'O':'100 110 111 210 211 221 310 311 321',
         'D6':'001 100 110 101 102 103 112 211 213'}


def orbit(h,group):
    if group=='O':
        return {tuple(x*s for x,s in zip(v,signs))
                for v in permutations(h) for signs in product([-1,1],repeat=3)}
    a,b,c=h
    pts=set()
    # generators: 60 degrees and horizontal half-turn about Cartesian x.
    for _ in range(6):
        pts.update([(a,b,c),(a,-a-b,-c)])
        a,b = -b,a+b
    return pts


def dim(l,g):
    # Character at 2pi/n. Use integer periodic cumulative 2*cos(2pi*j/n).
    def chi(n):
        seq = {2:(2,-2),3:(2,-1,-1),4:(2,0,-2,0),6:(2,1,-1,-2,-1,1)}[n]
        return 1+sum(seq[j%n] for j in range(1,l+1))
    if g=='O':
        return (2*l+1 + 9*chi(2)+8*chi(3)+6*chi(4))//24
    return (2*l+1+7*chi(2)+2*chi(3)+2*chi(6))//12


def rows(l,group,orbits):
    output=[]
    for orbit_pts in orbits:
        vectors=[(a,(a+2*b)*pow(S,-1,P)%P,c*T%P) if group=='D6' else (a,b,c)
                 for a,b,c in orbit_pts]
        values=[]
        for t in range(2*l+1):
            u=(1-t*t,I*(1+t*t),2*t)
            values.append(sum(pow(sum(v*w for v,w in zip(pt,u))%P,l,P)
                              for pt in vectors)%P)
        output.append(values)
    return output


def spectrum(l,group,orbits):
    rows=[]
    orders=np.arange(-l,l+1)[:,None]
    for pts in orbits:
        v=np.array([(a,(a+2*b)/sqrt(3),c*sqrt(3/8)) if group=='D6' else (a,b,c)
                    for a,b,c in pts])
        theta=np.arccos(v[:,2]/np.linalg.norm(v,axis=1))
        phi=np.arctan2(v[:,1],v[:,0])
        vals=sph_harm_y(l,orders,theta,phi)*sqrt(4*pi/(2*l+1))
        rows.append(vals.mean(axis=1))
    return np.linalg.svd(rows,compute_uv=False)[:dim(l,group)]


def main():
    published=defaultdict(list)
    for row in csv.DictReader((ROOT/'texture_sets.csv').open()):
        published[row['group'],int(row['L'])].append(tuple(map(int,row['indices'].split())))
    blocks={(r['group'],int(r['degree'])):int(r['invariant_dim'])
            for r in csv.DictReader((ROOT/'texture_blocks.csv').open())}
    for group,names in MENUS.items():
        orbits=[orbit(tuple(map(int,s)),group) for s in names.split()]
        selected=(0,2) if group=='O' else (2,3,4,6)
        extrema=[]
        dims=[]
        admissible=set(combinations(range(9),0))
        previous=0
        for l in range(0,49,2):
            d=dim(l,group)
            dims.append(d)
            # GSAS-II OdfChk selection rules; the constant is included here.
            tabulated = (1+l//12-int(l%12==2) if group=="O" else 1+l//6)
            assert d==blocks[group,l]==tabulated
            size=max(dims)
            evaluations=rows(l,group,orbits)
            # Check full-degree ranks for every cumulative design; inclusion
            # preserves the lower-degree certificates when size increases.
            valid=set()
            for ix in combinations(range(9),size):
                if any(t in admissible for t in combinations(ix,previous)):
                    r=nmod_mat([evaluations[i] for i in ix],P).rank()
                    assert r<=d
                    if r==d:
                        valid.add(ix)
            assert len(valid)==comb(9,size) and sorted(valid)==published[group,l]
            previous,admissible=size,valid
            if l<=22 and d:
                vals=spectrum(l,group,[orbits[i] for i in selected])
                extrema.extend(vals)
        print(group,dims,'L22 condition',max(extrema)/min(extrema))

if __name__=='__main__':
    main()
