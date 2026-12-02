"""Compute common-collinear-triple lemma for four/six abscissas over four primes."""
from itertools import combinations
from collections import Counter

def abscissas(p,n):
    todo=set(combinations(range(p),n))
    while todo:
        xs=min(todo)
        orbit={tuple(sorted((a*x+b)%p for x in xs)) for a in range(1,p) for b in range(p)}
        todo-=orbit
        yield xs,len(orbit)

def common(p,xs):
    triples=set(combinations(range(len(xs)),3))
    forced=triples.copy()
    nonline=False
    def visit(ys,slopes):
        nonlocal nonline
        i=len(ys)
        if i==len(xs):
            nonline|=len(slopes)>1
            forced.intersection_update((a,b,c) for a,b,c in triples if
                  ((xs[b]-xs[a])*(ys[c]-ys[a])-(xs[c]-xs[a])*(ys[b]-ys[a]))%p==0)
            return
        for y in (range(p) if any(ys) else (0,1)):
            new=slopes|{(y-z)*pow((xs[i]-xs[j])%p,-1,p)%p for j,z in enumerate(ys)}
            if len(new)<len(xs):
                visit(ys+[y],new)
    visit([0,0],{0})
    return nonline,bool(forced)
if __name__=='__main__':
    for p in (5,7,11,13):
        for n in (4,6):
            if n>p:continue
            counts=Counter()
            for xs,mul in abscissas(p,n):
                counts[common(p,xs)]+=mul
            print(p,n,dict(counts))
