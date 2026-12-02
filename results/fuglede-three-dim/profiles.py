"""Classify centered line-count polynomials and search compatible profiles at 39."""
import argparse
from itertools import product
from functools import cache
from math import prod
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'fuglede-finite-groups'))
from projections import masks, translated

P = 13

@cache
def values(c):
    return tuple(sum(a*x**i for i,a in enumerate(c)) % P for x in range(P))

@cache
def catalog(d,h,m=3):
    rows=[]
    for j in range(1,d+1):
        for coeff in product(range(P),repeat=j):
            if not coeff[-1]: continue
            c=coeff[:-1]+(0,coeff[-1])+(0,)*(d-j)
            if sum(values(c))==m*P and max(values(c))<=h:
                rows.append(c)
    return rows

def compatible_rows(good,h,m=3):
    slopes=[s for s in range(P) if s not in good]
    L=len(slopes)
    d=L-2
    centered=catalog(d,h,m)
    free=[translated(c,t,P) for c in centered for t in range(P)]
    weights=[pow(prod(s-t for t in slopes if s!=t)%P,-1,P) for s in slopes]

    @cache
    def matrix(indices):
        return [[weights[i]*pow(weights[k],-1,P)*prod((s-slopes[b])*pow((slopes[k]-slopes[b])%P,-1,P)
                     for b in indices if b!=k)%P for k in indices] for i,s in enumerate(slopes)]

    def descend(j,domains):
        if not all(domains): return
        if j==0:
            for rows in product(*domains):
                if (sum(c[0] for c in rows)-m*(L-1))%P: continue
                f=[sum(values(c)[(y-s*x)%P] for c,s in zip(rows,slopes))-m*(L-1)
                   for x,y in product(range(P),repeat=2)]
                if all(v in range(0,(m+1)*P,P) for v in f):
                    yield rows
            return
        groups=[]
        for cs in domains:
            parts={}
            for c in cs: parts.setdefault(c[j],[]).append(c)
            groups.append(parts)
        indices=tuple(sorted(range(L),key=lambda i:len(groups[i]))[:L-1-j])
        mat=matrix(indices)
        for vals in product(*(groups[i] for i in indices)):
            parts=[g.get(sum(a*b for a,b in zip(row,vals))%P) for g,row in zip(groups,mat)]
            if all(parts):
                yield from descend(j-1,parts)

    yield from descend(d,[centered]*2+[free]*(L-2))

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('k',type=int)
    ap.add_argument('h',type=int)
    ap.add_argument("--m",type=int,default=3)
    ap.add_argument("--all",action="store_true")
    args=ap.parse_args()
    for mask in masks(P,args.k):
        rows=compatible_rows(mask,args.h,args.m)
        print(mask,sum(1 for _ in rows) if args.all else next(rows,None),flush=True)
