"""Maximum size of a planar cap with all parallel chords equal up to sign."""
from itertools import product


def coherent_cap(p):
    points=list(product(range(p),repeat=2))
    def chord(a,b):
        v=tuple((x-y)%p for x,y in zip(a,b))
        key=min(v,tuple(-x%p for x in v))
        slope=v[1]*pow(v[0],-1,p)%p if v[0] else p
        return slope,key
    base=[(0,0),(1,0),(0,1)]
    pairs={(a,b):chord(a,b) for a in points for b in points if a!=b}
    best=base
    def visit(chosen,remaining,keys):
        nonlocal best
        if len(chosen)>len(best):best=chosen
        for i,w in enumerate(remaining):
            if len(chosen)+len(remaining)-i<=len(best):break
            new=dict(pairs[w,v] for v in chosen)
            if len(new)==len(chosen) and all(keys.get(s,c)==c for s,c in new.items()):
                visit(chosen+[w],remaining[i+1:],keys|new)
    visit(base,[q for q in points if q not in base],
          dict(pairs[a,b] for i,a in enumerate(base) for b in base[:i]))
    return best
