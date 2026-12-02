"""Enumerate connectors first. Test source module feasibility using actual triangles."""
from itertools import product
from functools import lru_cache
from geometry import D,add,sub,scale,neg,turn,connector,module,vertices,edges
def canonical(s):
    images=[]
    for swap,x,y in product(range(2),(-1,1),(-1,1)):
        t=[(x*p[swap],y*p[1-swap]) for p in s]
        root=min(t)
        images.append(tuple(sorted(sub(p,root) for p in t)))
    return min(images)
# choice per occupied direction: turn sign and tip towards/away from this module.
@lru_cache(None)
def local(pattern):
    con=[]
    for d,item in zip(D,pattern):
        if item is None:continue
        sign,towards=item
        q=scale(2,d)
        v=scale(sign,turn(d))
        con.append((q,connector(q,v,scale(-1 if towards else 1,d))))
    for bits in product((0,1),repeat=4):
        mod=module((0,0),bits)
        pts=vertices(mod)
        wall={e for t in mod for e in edges(t)}
        if any(len(pts&vertices(c))!=2 or q not in pts&vertices(c) or c&mod
               or not wall.intersection(e for t in c for e in edges(t)) for q,c in con):continue
        ts=mod.union(*(c for q,c in con))
        if all(sum(b in t for t in ts) not in (4,8) for b in ((1,1),(1,-1),(-1,1),(-1,-1))):return True
    return False

def possible(s):
    s=set(s)
    es=[(p,d,add(p,d)) for p in sorted(s) for d in D[:2] if add(p,d) in s]
    domains={p:[None]*4 for p in s}
    last={p:max((j for j,(a,_,b) in enumerate(es) if p in (a,b)),default=-1) for p in s}
    def search(i,used):
        if i==len(es):return True
        p,d,q=es[i]; j=D.index(d)
        for sign in (-1,1):
            cell=add(add(scale(2,p),d),scale(sign,turn(d)))
            if cell in used:continue
            for towards in (False,True):
                domains[p][j]=(sign,towards)
                domains[q][j+2]=(-sign,not towards)
                if all(last[v]!=i or local(tuple(domains[v])) for v in (p,q)) and search(i+1,used|{cell}):return True
            domains[p][j]=domains[q][j+2]=None
        return False
    return search(0,set())
def main():
    layer={((0,0),)}
    for n in range(1,9):
        good=[s for s in layer if possible(s)]
        trees=sum(sum(add(p,d) in s for p in s for d in D[:2])==n-1 for s in good)
        print(n,len(layer),len(good),trees,flush=True)
        if n<8:layer={canonical((*s,q)) for s in layer for p in s for d in D if (q:=add(p,d)) not in s}
    assert (len(layer),len(good),trees)==(369,322,255)
if __name__=='__main__':main()
