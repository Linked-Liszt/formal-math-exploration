"""Three rows of the reciprocal orthogonal quotient at size 39."""
from collections import Counter
from itertools import product, combinations
from functools import cache

P=13
GRID=list(product(range(P),repeat=2))

def quotient():
    coeffs=[(7,0,0,0,11),(5,0,12,0,10),(3,0,5,0,6),
            (3,0,4,0,7),(7,0,7,0,3),(3,0,11,0,2)]
    pts=[]
    for x,y in GRID:
        numerator=sum(sum(a*pow(y-s*x,i,P) for i,a in enumerate(c))%P
                      for s,c in zip(range(7,13),coeffs))-15
        assert numerator in (0,P)
        if numerator:pts.append((x,y))
    return pts

def local_data():
    pts=quotient()
    # The fixed affine chart used by the layer certificate.
    pts=[(x,y) for x,y in GRID if ((2*x+10)%P,(2*y+10)%P) in pts]
    slopes=[]
    for s in range(P+1):
        counts=Counter(x if s==P else (y-s*x)%P for x,y in pts)
        if max(counts.values())>=8:slopes.append(s)
    assert slopes==[10]
    pts=[(x,(y-10*x)%P) for x,y in pts]
    R={r for r in range(P) if max(Counter((x+r*t)%P for x,t in pts).values())==3}
    assert R=={0,2,3,4,5,8,10,11}
    rows=[(t,sorted(x for x,u in pts if u==t)) for t in (11,1,10)]
    assert [len(xs) for _,xs in rows]==[8,8,6]
    return rows,R

def shapes(xs,R):
    def visit(h):
        if len(h)==len(xs):
            yield h
            return
        for a in (range(P) if h else (0,)):
            slopes=[(a-y)*pow(xs[len(h)]-xs[j],-1,P)%P for j,y in enumerate(h)]
            if all(s in R for s in slopes) and max(Counter(slopes).values(),default=0)<3:
                yield from visit(h+(a,))
    return list(visit(()))

PROJECTIVE=[(1,a,b) for a,b in GRID]+[(0,1,b) for b in range(P)]+[(0,0,1)]

@cache
def direction(a,b):
    v=tuple((x-y)%P for x,y in zip(a,b))
    inv=pow(next(x for x in v if x),-1,P)
    return tuple(x*inv%P for x in v)

def check():
    rows,R=local_data()
    direction_bit={d:1<<i for i,d in enumerate(PROJECTIVE)}
    pencils=[sum(direction_bit[w] for w in PROJECTIVE if sum(a*b for a,b in zip(v,w))%P==0)
             for v in PROJECTIVE]
    live=[([],0)]
    for i,(t,xs) in enumerate(rows):
        new=[]
        configs=shapes(xs,R)
        for base,dirs in live:
            for h in configs:
                for c in ([0] if i<2 else range(P)):
                    pts=[(x,(y+c)%P,t) for x,y in zip(xs,h)]
                    mask=dirs
                    for a,b in combinations(pts,2):
                        mask |= direction_bit[direction(a,b)]
                    for a,b in product(base,pts):
                        mask |= direction_bit[direction(a,b)]
                    if all((mask&line).bit_count()<=8 for line in pencils):
                        new.append((base+pts,mask))
        print('layer',t,'anchored shapes',len(configs),'partial lifts',len(new))
        assert len(configs)==(3,3,68)[i] and len(new)==(3,3,0)[i]
        live=new

if __name__=='__main__': check()
