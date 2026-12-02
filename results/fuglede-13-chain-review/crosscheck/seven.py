"""Exact two-sided 14-site search. Four parallel pairs in distinct time
slices are forced by the secant pencil. Extend in actual three-space."""
import itertools as it
import json
import os
from pathlib import Path
p=7
def normal(v):
    t=next(x for x in v if x)
    return tuple(x*pow(t,-1,p)%p for x in v)
def diff(x,y):
    return normal(tuple((a-b)%p for a,b in zip(x,y)))
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))%p
pts=list(it.product(range(p), repeat=3))
ds=sorted({normal(v) for v in pts[1:]})
index={d:i for i,d in enumerate(ds)}
pencils=[sum(1<<i for i,d in enumerate(ds) if dot(d,v)==0) for v in ds]
bits=[[0 if a==b else 1<<index[diff(a,b)] for b in pts] for a in pts]
rows=[[i for i,a in enumerate(pts) if a[0]==t] for t in range(p)]
def admissible(mask):
    return all((q&mask).bit_count()<=5 for q in pencils)
def extend(S,M,pair):
    for i in pair:
        incident=0
        for j in S:
            bit=bits[i][j]
            if bit&incident:
                return
            incident|=bit
        M |= incident
        if not admissible(M):
            return
        S=S+(i,)
    return S,M
def partner(S):
    good=set()
    for d in ds:
        if len({sum(dot(pts[i],d)==j for i in S) for j in range(p)})==1:
            good.add(d)
    def clique(n,candidates):
        if n==0:
            return True
        while len(candidates)>=n:
            a=candidates.pop()
            if clique(n-1,[b for b in candidates if diff(a,b) in good]):
                return True
        return False
    return clique(13,[v for v in pts[1:] if normal(v) in good])
def search(ts):
    # t is evaluation by the primal secant. y is the other quotient
    # coordinate, z the parallel direction of the four designated pairs.
    others=sorted(set(range(p))-set(ts))
    pairs={t:list(it.combinations(rows[t],2)) for t in others}
    leaves=[0,0,0,0]
    def finish(S,M,axis,level):
        leaves[level]+=1
        if level==3:
            assert not partner(S)
            return
        for a,b in pairs[others[level]]:
            u=bits[a][b]
            z=bits[0][1]
            if u!=z and axis and u!=axis:
                continue
            ext=extend(S,M,(a,b))
            if ext:
                finish(*ext,axis if u==z else u,level+1)
    def initial(i,S,M):
        if i==4:
            finish(S,M,0,0)
            return
        for y in ([0] if i<2 else [1] if i==2 else range(p)):
            for mid in ([0] if i<3 else range(p)):
                for step in ([1] if i==0 else [1,2,3]):
                    base=(ts[i]*p+y)*p
                    ext=extend(S,M,(base+(mid-step)%p,base+(mid+step)%p))
                    if ext:
                        initial(i+1,*ext)
    initial(0,(),0)
    return leaves
def main():
    todo=set(it.combinations(range(p),4))
    while todo:
        ts=min(todo)
        answer=search(ts)
        print(ts,answer,flush=True)
        Path(os.environ['TMPDIR'],f'seven-{ts}.json').write_text(json.dumps(answer))
        todo.difference_update(tuple(sorted((a*x+b)%p for x in ts)) for a in range(1,p) for b in range(p))
if __name__=='__main__':
    main()
