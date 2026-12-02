"""Exact one-source tails of the two one-hole minimum problems."""
from itertools import product, combinations
from collections import Counter
from onehole import shapes,tile_options
from verify import DIR,add,audit_tiles,prior

def genuine(N):
    for k in range(2,(N-10)//2+1):
        assert k+2<=9   # even grid cycle length <=8 in these calls
        for arrows,src in shapes(1,k):
            for ts in tile_options(arrows,src,N):
                try: m,s,f,h=audit_tiles(ts)
                except AssertionError:continue
                if m==h==1 and s<=N:return ts

SIGNS=((1,1),(-1,1),(-1,-1),(1,-1))
def pinched(N,segments=False):
    target=N
    if segments:N+=2
    cap=N+(N-12)//2
    def grow(cells,tiles,frontier,forbidden,split):
        while frontier:
            c,j=frontier[-1]
            frontier=frontier[:-1]
            if c in cells or (c,j) in forbidden:continue
            found=grow(cells,tiles,frontier,forbidden|{(c,j)},split)
            if found:return found
            for mask in (1,2,4,8,7,11,13,14,5,10):
                opposite=mask in (5,10)
                if not (mask>>j)&1 or (split and opposite):continue
                if tiles+mask.bit_count()>cap:continue
                ports=[i for i in range(4) if (mask>>i)&1]
                if any((c,i) in forbidden for i in ports):continue
                new=[(add(c,SIGNS[i]),(i+2)%4) for i in ports]
                found=grow(cells|{c:mask},tiles+len(ports),frontier+new,forbidden,split or opposite)
                if found:return found
            return
        ts=set()
        for (x,y),mask in cells.items():
            for i,(a,b) in enumerate(SIGNS):
                if mask>>i&1:ts.add(tuple(sorted(((x,y),(x+a,y),(x,y+b)))))
        edges=Counter(e for t in ts for e in combinations(t,2))
        nb=Counter(p for e,k in edges.items() if k==1 for p in e)
        pinch=[p for p,k in nb.items() if k==4]
        if len(pinch)!=1:return
        try:m,s,f,h=audit_tiles(ts,pinch[0])
        except AssertionError:return
        q=pinch[0]
        dirs={(v[0]-q[0],v[1]-q[1]) for e,k in edges.items() if k==1 and q in e for v in e if v!=q}
        aligned=sum((-x,-y) in dirs for x,y in dirs)//2
        score=s-aligned if segments else s
        if m==h==1 and score<=target:return (ts,q,score)
    for bits in product(range(2),repeat=4):
        cells={c:15^(1<<((i+bits[i]+3)%4)) for i,c in enumerate(DIR)}
        frontier=[(add(c,SIGNS[j]),(j+2)%4) for c,mask in cells.items() for j in range(4) if mask>>j&1]
        result=grow(cells,12,frontier,set(),False)
        if result:return result

if __name__=='__main__':
    import sys
    fun={'pinched':pinched,'genuine':genuine,'segments':lambda n:pinched(n,True)}[sys.argv[1]]
    for N in map(int,sys.argv[2:]):
        witness=fun(N)
        print(N,witness,flush=True)
        if witness:break
