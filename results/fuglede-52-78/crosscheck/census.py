"""Projection tomography over F13. Match partial syndromes of profile coefficients."""
from collections import defaultdict, Counter
from functools import cache
from itertools import combinations, product
import json
from pathlib import Path
import numpy as np

D = Path(__file__).resolve().parents[1]
P = 13
T = np.arange(P)
X,Y = np.indices((P,P))
def matrices():
    for a,b,c,d in product(range(P),repeat=4):
        if (a*d-b*c)%P:
            dirs = tuple((v*pow(u,-1,P))%P if u%P else P
                         for u,v in [(a+b*s,c+d*s) for s in range(P)]+[(b,d)])
            yield (a,b,c,d),dirs

@cache
def library(degree,m,height):
    # Enumerate by successive forward differences at the origin, a basis
    # of polynomial functions in degrees below the characteristic.
    from math import comb
    basis=np.array([[comb(i,k) for i in range(P)] for k in range(degree+1)])
    # Convert Newton coordinates to monomials by multiplying falling factorials.
    pol=np.array([1]); change=np.zeros((degree+1,degree+1),dtype=int)
    for k in range(degree+1):
        change[k,:len(pol)]=pol
        pol=np.convolve(pol,[-k,1])*pow(k+1,-1,P)%P
    rows=[]
    for top in product(range(P),repeat=degree-1):
        block=np.array([(c,b,*top) for c,b in product(range(P),repeat=2)])
        values=block@basis%P
        select=(values.sum(1)==P*m)&(values.max(1)<=height)&(values.max(1)>m)
        for coeff,v in zip(block[select]@change%P,values[select]):
            rows.append((tuple(map(int,coeff)),bytes(v.astype('uint8'))))
    return rows

def firstshift(v):
    return min(range(P),key=lambda i:v[i:]+v[:i])

def grids(good,m=4,height=10):
    bad=sorted(set(range(P))-set(good))
    L=len(bad); d=L-2
    addresses=[(Y-s*X)%P for s in bad]
    cap=m # maximum mass on a vertical fiber
    rows=library(d,m,height)
    fixed=[r for r in rows if firstshift(r[1])==0]
    @cache
    def match(j,dom):
        # Split the variables into halves, hash sums on one side.
        groups=[[],[]]; sizes=[1,1]
        for i in sorted(range(L),key=lambda i:-len(dom[i])):
            side=0 if not groups[0] else 1 if not groups[1] else int(sizes[1]<sizes[0]); groups[side].append(i); sizes[side]*=len(dom[i])
        parts=[]
        for ix in groups:
            keys=list(product(*(dom[i] for i in ix)))
            matrix=np.array([[pow(bad[i],r,P) for r in range(j+1)] for i in ix])
            syndromes=np.array(keys)@matrix%P
            parts.append((keys,syndromes))
        left=defaultdict(list)
        for k,s in zip(*parts[0]): left[tuple(s)].append(k)
        out=[]
        for k,s in zip(*parts[1]):
            for h in left.get(tuple(-s%P),[]):
                vals=dict(zip(groups[0]+groups[1],h+k))
                out.append(tuple(vals[i] for i in range(L)))
        return out
    def solve(j,pools):
        if j:
            ds=[defaultdict(list) for _ in bad]
            for pool,by in zip(pools,ds):
                for rec in pool: by[rec[0][j]].append(rec)
            for vals in match(j,tuple(tuple(sorted(by)) for by in ds)):
                yield from solve(j-1,[by[v] for by,v in zip(ds,vals)])
        else:
            for selection in product(*pools):
                offset=m*(L-1)
                if (sum(c[0] for c,v in selection)-offset)%P: continue
                numerator=sum(np.frombuffer(v,np.uint8)[a].astype(int) for (c,v),a in zip(selection,addresses))-offset
                if numerator.min()>=0 and numerator.max()<=P*cap and not (numerator%P).any():
                    yield (numerator//P).astype('uint8').tobytes()
    yield from solve(d,[fixed,fixed]+[rows]*(L-2))

def normalized(g,bad):
    offsets=[]
    for s in bad[:2]:
        row=bytes(np.bincount(((Y-s*X)%P).ravel(),weights=g.ravel(),minlength=P).astype('uint8'))
        offsets.append(firstshift(row))
    dx=(offsets[0]-offsets[1])*pow(bad[1]-bad[0],-1,P)%P
    dy=(offsets[0]+bad[0]*dx)%P
    return np.roll(g,(-dx,-dy),axis=(0,1)).tobytes()

def main():
    transforms=list(matrices()); covered=set(); tally=Counter()
    for path in sorted((D/'census').glob('*.json')):
        doc=json.loads(path.read_text()); good=doc['mask']; bad=sorted(set(range(14))-set(good))
        images={tuple(sorted(perm[i] for i in good)) for mat,perm in transforms}
        assert not images&covered
        covered.update(images)
        generated=list(grids(good)); unseen=set(generated)
        assert len(unseen)==len(generated)
        stabilizer=[mat for mat,perm in transforms if all(perm[i] in good for i in good)]
        orbits=[]
        while unseen:
            h=np.frombuffer(next(iter(unseen)),np.uint8).reshape(P,P)
            orbit={normalized(h[(a*X+b*Y)%P,(c*X+d*Y)%P],bad) for a,b,c,d in stabilizer}
            assert orbit<=unseen
            orbits.append(orbit); unseen-=orbit
        for rec in doc['affine_classes']:
            g=np.frombuffer(bytes.fromhex(rec['grid']),np.uint8).reshape(P,P)
            key=normalized(g,bad)
            index=next(i for i,o in enumerate(orbits) if key in o)
            count=len(orbits.pop(index))
            assert count==rec['translation_classes']
            height=max(np.bincount((X if s==P else (Y-s*X)%P).ravel(),weights=g.ravel()).max() for s in range(14))
            assert (height,g.max())==(rec['height'],rec['fiber'])
            tally[int(height),int(g.max())]+=count
        assert not orbits
        print(path.stem,len(generated),flush=True)
    assert covered==set(combinations(range(14),8))|set(combinations(range(14),9))
    print(tally,sum(tally.values()))
if __name__=='__main__': main()
