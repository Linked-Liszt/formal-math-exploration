"""Labelled two-colour cells and one representative per translation/D4 orbit."""
from itertools import combinations, product
from collections import Counter
from math import comb
import csv
from pathlib import Path

def run(folder):
    for p,kmax in ((2,4),(3,9),(4,16),(5,8)):
        sites=range(p*p)
        def index(x,y): return x%p*p+y%p
        maps=[]
        for swap,s,t,a,b in product(range(2),(1,-1),(1,-1),range(p),range(p)):
            perm=[]
            for x,y in product(range(p),repeat=2):
                if swap: x,y=y,x
                perm.append(index(s*x+a,t*y+b))
            maps.append((perm,not swap and s==t==-1,(-1)**swap*s*t<0,not swap and s==t==1 and (a,b)!=(0,0)))
        lag=[[index(x//p-y//p,x%p-y%p) for y in sites] for x in sites]
        # Opposite differences in signed base 32 digits. No carry can cancel a nonzero digit.
        opposite=[lag[0][d] for d in sites]
        def weight(d):
            e=opposite[d]
            return (int(d>e)-int(d<e))*32**min(d,e)
        weights=[[weight(d) for d in row] for row in lag]
        with (folder/f'cells-{p}.csv').open('w') as f:
            writer=csv.writer(f)
            writer.writerow(['A_mask','B_mask','nA','nB','union_centric','planar_chiral','joint_period','union_linear_mask','union_translation_order','labelled'])
            for k in range(2,kmax+1):
                seen=set()
                total=hits=0
                for S in combinations(sites,k):
                    U=sum(1<<x for x in S)
                    if U in seen: continue
                    images=Counter()
                    stabilizer=[]
                    linear_parts=set()
                    for transform,(perm,inv,rev,tr) in enumerate(maps):
                        image=sum(1<<perm[x] for x in S)
                        images[image]+=1
                        if image==U:
                            stabilizer.append((perm,inv,rev,tr))
                            linear_parts.add(transform//(p*p))
                    linear_mask=sum(1<<op for op in linear_parts)
                    union_periods=1+sum(tr for _,_,_,tr in stabilizer)
                    seen.update(images)
                    total+=len(images)*(2**k-2)
                    assigned=set()
                    for size in range(1,k):
                        for A in combinations(S,size):
                            am=sum(1<<x for x in A)
                            if am in assigned: continue
                            B=[x for x in S if not am>>x&1]
                            if sum(weights[x][y] for x in A for y in B): continue
                            copies=set()
                            cent=revflag=period=False
                            for perm,inv,rev,tr in stabilizer:
                                image=sum(1<<perm[x] for x in A)
                                copies.add(image)
                                if image==am:
                                    cent|=inv
                                    revflag|=rev
                                    period|=tr
                            assigned.update(copies)
                            if cent: continue
                            count=len(images)*len(copies)
                            hits+=count
                            writer.writerow((am,U^am,size,k-size,int(any(t[1] for t in stabilizer)),int(not revflag),int(period),linear_mask,union_periods,count))
                assert total==comb(p*p,k)*(2**k-2)
                print(p,k,total,hits,flush=True)
if __name__=='__main__':
    import sys
    run(Path(sys.argv[1]))

def raw_first_test():
    """Independent labelled sweep without orbit pruning or packed cross counts."""
    for p,limit in ((3,6),(4,6),(5,5)):
        sites=range(p*p)
        lag=[[((a//p-b//p)%p)*p+(a%p-b%p)%p for b in sites] for a in sites]
        neg=[lag[0][i] for i in sites]
        total=0
        exceptional=Counter()
        for k in range(2,limit+1):
            for union in combinations(sites,k):
                for size in range(1,k):
                    for A in combinations(union,size):
                        B=[b for b in union if b not in A]
                        v=sorted(lag[a][b] for a in A for b in B)
                        total+=1
                        if sorted(neg[d] for d in v)!=v: continue
                        if any(all(lag[c][a] in A for a in A) and all(lag[c][b] in B for b in B) for c in sites): continue
                        exceptional[k]+=1
        assert total=={3:11328,4:656616,5:1785400}[p]
        assert exceptional==({4:384,5:1536,6:8064} if p==4 else {})
        print('raw first test',p,total,exceptional)
