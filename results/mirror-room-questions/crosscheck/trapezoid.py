"""Intersect the physical ray directly with all actual walls and seams."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from geometry import add,sub,scale,cross,neg

def third(i,j):return -6+12*i+6*j,6*j
def edges(poly):return list(zip(poly,poly[1:]+poly[:1]))
def key(a,b):return tuple(sorted((a,b)))
def main():
    walls=defaultdict(list)
    rings=[]
    for i,j in product(range(-4,4),repeat=2):
        a,b,c,d=(third(i+u,j+v) for u,v in ((0,0),(1,0),(0,1),(1,1)))
        for outer in ((a,b,c),(d,c,b)):
            # inner = centre + (outer-centre)/2
            sums=tuple(map(sum,zip(*outer)))
            inner=[add(scale(F(1,2),v),scale(F(1,6),sums)) for v in outer]
            tiles=[]
            for k in range(3):
                l=(k+1)%3
                tile=(outer[k],outer[l],inner[l],inner[k])
                tiles.append(tile)
                for p,q in edges(tile):walls[key(p,q)].append(tile)
            rings.append(tiles)
    for ring in rings:
        assert all(len(walls[key(t[2],t[3])])==1 for t in ring)
        assert all(len(walls[key(t[0],t[3])])==2 for t in ring)
    # Test the predicted parity on a full cycle basis by integrating the
    # difference of the two mod-2 edge weights over the dual graph.
    # Coordinates scaled integrally by 4 (centres of trapezoids are means).
    holes=[tuple((sum(t[0][j] for t in ring)*4)//3 for j in (0,1)) for ring in rings]
    def centre(t):return tuple(sum(p[j] for p in t) for j in (0,1))
    def cuts(p,q):
        return sum((p[1]>y)!=(q[1]>y) and
                   (cross(sub(q,p),sub((x,y),p))>0)==(q[1]>p[1]) for x,y in holes)
    dual=defaultdict(list)
    for (p,q),ts in walls.items():
        if len(ts)!=2:continue
        t,u=ts
        mid=scale(2,add(p,q))
        weight=(1+cuts(centre(t),mid)+cuts(mid,centre(u)))%2
        dual[t].append((u,weight));dual[u].append((t,weight))
    seed=next(iter(dual))
    value={seed:0};todo=[seed]
    while todo:
        t=todo.pop()
        for u,w in dual[t]:
            if u in value:assert value[u]==value[t]^w
            else:value[u]=value[t]^w;todo.append(u)
    assert len(value)==384
    rank=sum(map(len,dual.values()))//2-len(value)+1
    print('dual cycle rank',rank)
    a,b,c=(0,6),(F(15,2),F(-7,2)),(18,-12)
    crossings=[]
    for p,q in ((a,b),(b,c)):
        v=sub(q,p)
        for (x,y),touch in walls.items():
            w=sub(y,x)
            det=cross(v,w)
            if not det:
                if cross(sub(x,p),v)==0:
                    k=0 if v[0] else 1
                    lo,hi=sorted(F(z[k]-p[k],v[k]) for z in (x,y))
                    assert hi<=0 or lo>=1
                continue
            s=F(cross(sub(x,p),w),det)
            t=F(cross(sub(x,p),v),det)
            if not (0<=s<=1 and 0<=t<=1):continue
            if s in (0,1) and (p if s==0 else q) in (a,c):
                assert len(touch)==2
                continue
            assert 0<t<1
            if 0<s<1:
                assert len(touch)==2
                crossings.append((p,s))
            else:
                assert len(touch)==1 and (p if s==0 else q)==b
                dot=lambda u,v:u[0]*v[0]+3*u[1]*v[1]
                v0=sub(b,a)
                reflected=sub(scale(F(2*dot(v0,w),dot(w,w)),w),v0)
                assert cross(reflected,sub(c,b))==0 and dot(reflected,sub(c,b))>0
    for p in (a,c):
        assert sum(p in t[:2] for ring in rings for t in ring)==12
        j=F(p[1],6);i=F(p[0]+6-6*j,12)
        assert (i-j)%3==2 # macrotriangle colour of G
    print(len(rings),'rings;',len(crossings),'interior seam crossings; one bounce')
if __name__=='__main__':main()
