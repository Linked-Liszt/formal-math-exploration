"""Independently reconstruct the 78-point local join. No submitted imports.
Generate a six-point slice as a graph on six abscissas along a MISSING
direction. Compare all choices of six axes with a Boolean-table word."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations,product,permutations
from math import prod
F=range(13)
axes=range(14)
@lru_cache(None)
def label(S):
    return min(tuple(sorted((a*x+b)%13 for x in S)) for a,b in product(F[1:],F))
def labels(vals):
    return label(tuple(sorted(vals)))
def value(x,y,s):
    return x if s==13 else (y-s*x)%13
def signatures(R):
    missing=sorted(set(axes)-set(R))
    s=missing[0]
    # X=y-s*x, Y=x; original slope r becomes dY/dX=1/(r-s).
    L={0 if r==13 else pow((r-s)%13,-1,13) for r in R}
    out=set()
    for X in combinations(F,6):
        if X!=label(X):continue
        def visit(Y):
            i=len(Y)
            if i==6:
                pts=[(y,(x+s*y)%13) for x,y in zip(X,Y)]
                out.add(tuple(labels(value(x,y,r) for x,y in pts) for r in missing))
                return
            for y in F:
                slopes=[(y-v)*pow((X[i]-X[j])%13,-1,13)%13 for j,v in enumerate(Y)]
                if set(slopes)<=L and max(slopes.count(r) for r in slopes)<4:
                    visit(Y+[y])
        visit([0])
    return out
def quads(slopes,limited=False):
    # Simultaneously centered quadratics, and affine profiles with first two constants zero.
    coords=[[(y-s*x)%13 for x,y in product(F,repeat=2)] for s in slopes]
    def grids(domains):
        for gs in product(*domains):
            if limited and max(map(max,gs))>10:continue
            if (sum(g[0] for g in gs)-18)%13:continue
            vals=[sum(g[i] for g,i in zip(gs,col))-18 for col in zip(*coords)]
            if limited:
                assert not set(vals)<=set(range(0,79,13))
            if set(vals)<={0,13}:
                yield [divmod(i,13) for i,t in enumerate(vals) if t]
    for a in F[1:]:
        domains=[]
        for s in slopes:
            lead=a*pow(prod(s-t for t in slopes if t!=s),-1,13)%13
            rows=[]
            for b in F:
                g=[(b+lead*i*i)%13 for i in F]
                deficit=78-sum(g)
                if deficit<0 or deficit%13:continue
                for choice in combinations([i for i in F if g[i]==0],deficit//13):
                    rows.append([13 if i in choice else t for i,t in enumerate(g)])
            domains.append(rows)
        yield from grids(domains)
    for coeff in product(F[1:],repeat=4):
        if sum(coeff)%13 or sum(a*s for a,s in zip(coeff,slopes))%13:continue
        for c in F:
            constants=[0,0,c,(18-c)%13]
            yield from grids([[[(a*i+b)%13 for i in F]] for a,b in zip(coeff,constants)])
def words_and_marks(grids):
    words=set()
    marks=defaultdict(set)
    for grid in grids:
        for r in axes:
            rows=[[] for i in F]
            for x,y in grid:
                rows[value(x,y,r)].append(y if r==13 else x)
            if max(map(len,rows))==6:
                word=[labels(row) for row in rows]
                words.update(tuple(word[(a*t+b)%13] for t in F) for a,b in product(F[1:],F))
            if max(map(len,rows))<11:continue
            for b,row in enumerate(rows):
                if row:continue
                for a in F[1:]:
                    if len(rows[(a+b)%13])!=4:continue
                    ls=[rows[(a*t+b)%13] for t in F]
                    key=tuple(map(len,ls))
                    reduced=[]
                    for row in ls:
                        mu=(sum(row)*pow(len(row),-1,13))%13 if row else 0
                        reduced.append([(x-mu)%13 for x in row])
                    marks[key].add(min(tuple(tuple(sorted((x*c)%13 for x in row)) for row in reduced) for c in F[1:]))
    return words,marks
def join(rows,words):
    rows=list(rows)
    index={}
    for i in range(8):
        for j,row in enumerate(rows):
            k=i,row[i]
            index[k]=index.get(k,0)|(1<<j)
    def visit(axes_left,pools):
        if not axes_left:return 1
        i,*rest=axes_left
        count=0
        for w in possible[i]:
            child=[m&index.get((i,v),0) for m,v in zip(pools,w)]
            if all(child):count+=visit(rest,child)
        return count
    possible=[[w for w in words if all((i,v) in index for v in w)] for i in range(8)]
    return [len(x) for x in possible],sum(visit(ix,[(1<<len(rows))-1]*13) for ix in combinations(range(8),6))
def main():
    grids=[]
    for s in (7,8,9):
        addition=list(quads((s,10,11,12)))
        print('quadratic/affine',s,len(addition),flush=True)
        grids+=addition
    assert len(grids)==24
    from coverage_review import partition
    from rows_blind import common
    partition([sum(1<<r for r in (s,10,11,12)) for s in (7,8,9)],4)
    partition([sum(1<<r for r in (10,11,12))],3)
    for s in (7,8,9):assert not list(quads((s,10,11,12),limited=True))
    eligible={u for u in combinations(F,6) if u==label(u) and common(13,u)[0]}
    triangle=[pt for pt in product(F,repeat=2) if sum(pt)>12]
    for grid in grids+[triangle]:
        maxima=[]
        for s in axes:
            rows=[[] for i in F]
            for x,y in grid:rows[value(x,y,s)].append(y if s==13 else x)
            sizes=sorted(map(len,rows))
            if sizes[-1]==6:assert any(labels(row) not in eligible for row in rows)
            else:maxima.append(sizes[-1])
            if sizes[-1]>=11:
                assert sizes==(list(F) if grid==triangle else [0,1,1,3,3,4,4,9,9,10,10,12,12])
        assert sorted(maxima)==([12,12,12] if grid==triangle else [10,10,10,12])
    profiles=0
    for c in product(F,repeat=4):
        g=[sum(a*x**j for j,a in enumerate(c))%13 for x in F]
        if len(set(g))>1 and max(g)<=9 and sum(g)==78:
            profiles+=1
            assert sum((v-6)**2 for v in g)==78
    assert profiles==104
    words,_=words_and_marks(grids)
    _,marks=words_and_marks(grids+[[pt for pt in product(F,repeat=2) if sum(pt)>12]])
    assert len(words)==260 and len(marks)==2
    for k,lists in marks.items():
        assert len(lists)==1
        counts=[]
        rows=next(iter(lists))
        for a,b in product(F[1:],repeat=2):
            for row in rows:
                if len(row) not in (2,3,4):continue
                def allowed(y):
                    if set((a*x+b*v)%13 for x,v in zip(row,y))!=set(row):return False
                    if len(row)!=4:return True
                    return any(((v-y[0])*(row[1]-row[0])-(x-row[0])*(y[1]-y[0]))%13 for x,v in zip(row,y))
                if not any(allowed(y) for y in permutations(row)):break
            else:counts.append((a,b))
        assert not counts
    for R in [(0,1,2,3,7,13),(0,1,2,3,4,13),(0,1,2,3,5,13),(0,1,2,3,8,13),(0,1,2,6,9,13)]:
        sig=signatures(R)
        candidates,solutions=join(sig,words)
        print(R,len(sig),candidates,solutions,flush=True)
        assert solutions==0
if __name__=='__main__':main()
