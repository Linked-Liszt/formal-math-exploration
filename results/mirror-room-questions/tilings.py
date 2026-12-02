"""Exact check of the two published triangle-tiling examples mentioned in Q4."""
from fractions import Fraction as F
from itertools import combinations,product
from trapezoids import cross,sub

# Appendix C, metric 3 du^2 + dv^2 up to scale.
K27=[(1,-3),(-2,-6),(-1,-3),(-4,0),(-2,0),(-2,2),(-1,3),(-2,6),(1,3),(2,6),(2,0),
     (6,0),(6,6),(7,3),(10,6),(9,3),(12,0),(10,0),(10,-2),(9,-3),(10,-6),(7,-3),
     (6,-6),(5,-3),(4,-4),(3,-3),(2,-6)]
def on(a,b,p):
    return cross(a,b,p)==0 and all(min(x,y)<=z<=max(x,y) for x,y,z in zip(a,b,p))
def simple(loop):
    edges=list(zip(loop,loop[1:]+loop[:1]))
    for i,(a,b) in enumerate(edges):
        assert cross(a,b,edges[(i+1)%len(loop)][1])!=0
    for (a,b),(c,d) in combinations(edges,2):
        if {a,b}&{c,d}:continue
        assert not any((on(a,b,c),on(a,b,d),on(c,d,a),on(c,d,b)))
        assert cross(a,b,c)*cross(a,b,d)>=0 or cross(c,d,a)*cross(c,d,b)>=0
    assert len(set(loop))==len(loop)
    return edges

def check():
    edges=simple(K27)
    # Lattice coordinates in the primitive basis of the A-lattice.
    coords=lambda p:(F(p[0],4)-F(p[1],12),F(p[1],6))
    def dot(p,q):return 3*p[0]*q[0]+p[1]*q[1]
    for a,b in edges:
        d=sub(b,a)
        def refl(p):
            r=sub(p,a)
            k=F(2*dot(r,d),dot(d,d))
            return a[0]+k*d[0]-r[0],a[1]+k*d[1]-r[1]
        for p in ((0,0),(4,0),(2,6)):
            assert all(v.denominator==1 for v in coords(refl(p)))
        # The involution preserves the A-lattice in both directions.
    interior=set()
    for j in range(-2,3):
        for x in range(-4,13):
            if (x-j)%2:continue
            p=(x,3*j)
            is_a=all(v.denominator==1 for v in coords(p))
            if any(on(a,b,p) for a,b in edges):
                assert is_a or p in K27
            else:
                parity=sum((a[1]>p[1])!=(b[1]>p[1]) and
                           (cross(a,b,p)>0)==(b[1]>a[1]) for a,b in edges)%2
                if parity:
                    assert is_a
                    interior.add(p)
    assert interior=={(0,0),(8,0)}
    # Triangular coordinates for the equilateral lattice, scaled by three.
    nbr=[(3,0),(0,3),(-3,3),(-3,0),(0,-3),(3,-3)]
    star=[]
    for a,b in zip(nbr,nbr[1:]+nbr[:1]):
        star.extend([a,tuple((x+y)//3 for x,y in zip(a,b))])
    assert len(simple(star))==12
    return star
