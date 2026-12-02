"""Small one-source exclusion, by layers of C cells (no forbidden-edge recursion)."""
from geometry import D,RAYS,add,sub,cross,neg,certify,masks
from collections import defaultdict,Counter
from itertools import product

def inspect(shape):
    boundary=set()
    sites=set()
    for c,m in shape:
        for j,(dx,dy) in enumerate(RAYS[1::2]):
            if m>>j&1:
                a=add(c,(dx,0));b=add(c,(0,dy))
                sites.update((a,b,c))
                for p,q in ((a,b),(b,c),(c,a)):
                    edge=tuple(sorted((p,q)))
                    boundary.symmetric_difference_update((edge,))
    nb=defaultdict(list)
    for a,b in boundary:
        nb[a].append(sub(b,a))
        nb[b].append(sub(a,b))
    if sites-nb.keys()!={(0,0)}:return
    pinches=[p for p,r in nb.items() if len(r)!=2]
    if len(pinches)!=1:return
    rays=nb[pinches[0]]
    if len(rays)!=4:return
    flats=[p for p,r in nb.items() if len(r)==2 and not cross(*r)]
    if any(x%2 or y%2 for x,y in flats):return
    # A superset suffices for exclusion (in particular opposite C sectors can
    # be disconnected). Positive minima are certified separately.
    n=len(nb)+1-len(flats)
    return n,n-sum(neg(d) in rays for d in rays)//2

def main():
    # 15 - (one quadrant facing away from the source).
    away=[tuple(i for i,v in enumerate(RAYS[1::2]) if sum(a*b for a,b in zip(c,v))>0) for c in D]
    initial={tuple(sorted(zip(D,(15^(1<<i) for i in row)))) for row in product(*away)}
    # Only root symmetry is used, picking one representative of each orbit
    # of the four wings. The remaining growth is unreduced.
    def canonical(shape):
        forms=[]
        for i,s,t in product(range(2),(-1,1),(-1,1)):
            f=lambda p:(s*p[i],t*p[1-i])
            forms.append(tuple(sorted((f(p),sum(1<<RAYS[1::2].index(f(v)) for j,v in enumerate(RAYS[1::2]) if m>>j&1)) for p,m in shape)))
        return min(forms)
    layers=defaultdict(set)
    layers[12]={canonical(s) for s in initial}
    accepted=Counter()
    for n in range(12,20):
        for shape in layers.pop(n,set()):
            score=inspect(shape)
            if score:
                try:
                    _,ns,nm,h,p,_=certify(masks([(x,y,m) for (x,y),m in shape]))
                except AssertionError:pass
                else:
                    if h==1 and len(p)==1:
                        assert score==(ns,nm)
                        accepted[score]+=1
            cells=dict(shape)
            for c,m in shape:
                for i,d in enumerate(RAYS[1::2]):
                    q=add(c,d)
                    if not(m>>i&1) or q in cells:continue
                    for v in (1,2,4,8,5,10,7,11,13,14):
                        k=n+v.bit_count()
                        if k<=19 and v>>((i+2)%4)&1:
                            layers[k].add(tuple(sorted((*shape,(q,v)))))
    print('minimum split/maximal',min(a for a,b in accepted),min(b for a,b in accepted))
    assert min(a for a,b in accepted)==17 and min(b for a,b in accepted)==16
if __name__=='__main__':main()
