"""Seven parallel triples: affine orbit, coherent chord search, and lift check."""
from itertools import combinations, permutations, product

P=13
C=((0,0),(1,0),(0,1),(1,1),(2,4),(2,5),(3,5))
T=C[:3]
GRID=tuple(product(range(P),repeat=2))

def diff(a,b):
    return tuple((x-y)%P for x,y in zip(a,b))

def chord(a,b):
    x,y=diff(a,b)
    return (y*pow(x,-1,P)%P if x else P),min((x,y),(-x%P,-y%P))

def normalized_orbit():
    orbit=set()
    for o,u,v in permutations(C,3):
        a,b=diff(u,o)
        c,d=diff(v,o)
        inv=pow((a*d-b*c)%P,-1,P)
        orbit.add(tuple(sorted((((d*(x-o[0])-c*(y-o[1]))*inv)%P,
                                ((a*(y-o[1])-b*(x-o[0]))*inv)%P) for x,y in C)))
    return orbit

def checked_caps():
    chords={(a,b):chord(a,b) for a,b in permutations(GRID,2)}
    def extend(base,available,keys):
        if len(base)==7:
            yield tuple(sorted(base))
            return
        for i,u in enumerate(available):
            if len(base)+len(available)-i<7:
                break
            new=dict(chords[u,v] for v in base)
            if len(new)==len(base) and all(keys.get(s,w)==w for s,w in new.items()):
                yield from extend(base+[u],available[i+1:],keys|new)
    return set(extend(list(T),[u for u in GRID if u not in T],
                      dict(chords[a,b] for a,b in combinations(T,2))))

def check_lifts():
    lines=[(1,a,b) for a,b in GRID]+[(0,1,b) for b in range(P)]+[(0,0,1)]
    for h in range(P):
        heights=(0,0,0,0,h,h,h)
        ds={(0,0,1)}
        for i,j in combinations(range(7),2):
            x,y=diff(C[i],C[j])
            inv=pow(x or y,-1,P)
            ds.update((x*inv%P,y*inv%P,(heights[i]-heights[j]+k)*inv%P)
                      for k in range(-2,3))
        assert max(sum((a*x+b*y+c*z)%P==0 for x,y,z in ds) for a,b,c in lines)==12

def check():
    orbit=normalized_orbit()
    assert checked_caps()==orbit and len(orbit)==210
    triples=list(combinations(range(P),3))
    aps={tuple(sorted(((a-d)%P,a,(a+d)%P))): min(d,P-d)
         for a in range(P) for d in range(1,P)}
    for a in triples:
        for b in triples:
            if len({(i-j)%P for i in a for j in b})<=5:
                assert a in aps and b in aps and aps[a]==aps[b]
    check_lifts()

if __name__=='__main__':
    check()
