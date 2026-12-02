"""Compute six-point projection signatures as cliques in a fixed coordinate chart."""
from collections import defaultdict
from functools import cache
from itertools import combinations,product,permutations
from math import prod
from pathlib import Path
import sys
P=13
F=range(P)
plane=list(product(F,repeat=2))
RANGES=[(0,1,2,3,r,13) for r in (7,4,5,8)]+[(0,1,2,6,9,13)]
BAD=[(10,11,12)]+[(r,10,11,12) for r in (7,8,9)]
def value(pt,s):
    x,y=pt
    return x if s==13 else (y-s*x)%P
@cache
def label(values):
    return min(tuple(sorted((a*x+b)%P for x in values)) for a,b in product(range(1,P),F))
def tables(mask):
    absent=sorted(set(range(14))-set(mask))
    axes=[[value(pt,s) for pt in plane] for s in absent]
    # A chord is allowed iff every missing-axis projection separates its endpoints.
    allowed=[sum(1<<j for j in range(169) if all(q[i]!=q[j] for q in axes))
             for i in range(169)]
    out=set()
    def add(chosen,cand):
        if len(chosen)==6:
            for s in mask:
                seq=[value(plane[i],s) for i in chosen]
                if max(map(seq.count,seq))>4:return
            out.add(tuple(label(tuple(sorted(q[i] for i in chosen))) for q in axes))
            return
        while cand.bit_count()>=6-len(chosen):
            bit=cand&-cand; cand-=bit; i=bit.bit_length()-1
            add(chosen+[i],cand&allowed[i])
    # Any two sites can be translated/scaled to have first missing-axis
    # coordinates 0,1, keeping all slope directions and affine labels fixed.
    for j in range(1,169):
        if axes[0][j]==1 and (allowed[0]>>j)&1:
            add([0,j],allowed[j]&allowed[0])
    return out

@cache
def lifts(a,b,c):
    vals=tuple((a*i*i+b*i+c)%P for i in F)
    return [tuple(P if i in subset else n for i,n in enumerate(vals))
            for k in range(vals.count(0)+1) if sum(vals)+k*P==78
            for subset in combinations([i for i in F if not vals[i]],k)]

def quotient(bad):
    # Use literal linear moment equations for leading terms and linears.
    L=len(bad); K=6*(L-1)
    leading=[a for a in product(F,repeat=L) if not any(sum(v*s**i for v,s in zip(a,bad))%P for i in range(3))]
    linear=[b for b in product(range(1,P),repeat=L) if not any(sum(v*s**i for v,s in zip(b,bad))%P for i in range(2))]
    for a in leading:
        for b in ([(0,)*L] if any(a) else linear):
            choices=[[(c,q) for c in (F if any(a) or i>=2 else [0]) for q in lifts(a[i],b[i],c)] for i in range(L)]
            for rec in product(*choices):
                if (sum(c for c,q in rec)-K)%P: continue
                counts=[sum(q[value(pt,s)] for (_,q),s in zip(rec,bad))-K for pt in plane]
                if set(counts)<={0,P}:yield [pt for pt,n in zip(plane,counts) if n]
def data():
    words=set(); families=set()
    for bad in BAD:
        count=0
        for pts in quotient(bad):
            count+=1
            for s in range(14):
                rows=[tuple(sorted(q[1 if s==13 else 0] for q in pts if value(q,s)==t)) for t in F]
                if len(bad)==4 and all(len(r)==6 for r in rows):
                    q=[label(r) for r in rows]
                    words.update(tuple(q[(a*t+b)%P] for t in F) for a,b in product(range(1,P),F))
                if max(map(len,rows))>=11:
                    z=rows.index(())
                    for t,r in enumerate(rows):
                        if len(r)!=4:continue
                        ordered=[rows[(z+(t-z)*u)%P] for u in F]
                        families.add(min(tuple(tuple(sorted(k*(x-sum(v)*pow(len(v),-1,P))%P for x in v)) for v in ordered) for k in range(1,P)))
        print(bad,count,flush=True)
    return words,families
def main():
    words,families=data()
    assert len(words)==260 and len(families)==len({tuple(map(len,f)) for f in families})==2
    for f in families:
        possible=set(product(range(1,P),repeat=2))
        for r in f:
            if len(r) in (2,3,4):
                possible={ (a,b) for a,b in possible if any(
                    set((a*x+b*y)%P for x,y in zip(r,perm))==set(r)
                    and (len(r)!=4 or any(((y-perm[0])*(r[1]-r[0])-(x-r[0])*(perm[1]-perm[0]))%P for x,y in zip(r,perm)))
                    for perm in permutations(r))}
        assert not possible
    # Import the submitted implementation only for exact output comparison.
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
    import coupling
    assert words==set(coupling.sequences()) and families==set(coupling.rich_families())
    for mask in RANGES:
        rows=tables(mask); assert rows==set(coupling.signatures(mask))
        choices=[[q for q in words if set(q)<={r[j] for r in rows}] for j in range(8)]
        def join(axes,domains):
            if not axes:return True
            j,*rest=axes
            for w in choices[j]:
                remaining=[{r for r in d if r[j]==c} for d,c in zip(domains,w)]
                if all(remaining) and join(rest,remaining):return True
            return False
        assert not any(join(sorted(js,key=lambda j:len(choices[j])),[rows]*P) for js in combinations(range(8),6))
        print(mask,len(rows),list(map(len,choices)),flush=True)
if __name__=='__main__':main()
