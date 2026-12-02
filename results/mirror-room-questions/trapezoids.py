"""Unfold the four long-base bounces of Proposition 8.1 into attached rings."""
from fractions import Fraction as F
from itertools import pairwise
from collections import Counter
A=(-6,0); B=(6,0); G=(0,6)
C=(3,1); D=(-3,1); H=(0,4)
base=(A,B,G)
def cross(a,b,p):
    return (b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0])
def dot(a,b):return a[0]*b[0]+3*a[1]*b[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def reflection(p,a,b):
    d=sub(b,a); v=sub(p,a)
    t=F(2*dot(d,v),dot(d,d))
    return a[0]+t*d[0]-v[0],a[1]+t*d[1]-v[1]
def check():
    ray=[G,(F(90,19),0),(F(90,17),F(12,17)),(0,1),(-F(90,17),F(12,17)),(-F(90,19),0),G]
    faces=[(A,B),(B,G),(D,C),(G,A),(A,B)]
    # Check the original segments lie in the macrotriangle and outside the open hole.
    for p,q in pairwise(ray):
        assert all(cross(a,b,x)>=0 for a,b in [(A,B),(B,G),(G,A)] for x in (p,q))
        assert any(cross(a,b,p)<=0 and cross(a,b,q)<=0 for a,b in [(D,C),(C,H),(H,D)])
        for corner in (A,B,G,D,C,H):
            if corner not in (p,q) and cross(p,q,corner)==0:
                assert dot(sub(corner,p),sub(corner,q))>0
    mirrors=[]
    def image(p):
        for a,b in reversed(mirrors):p=reflection(p,a,b)
        return p
    trace=[G]
    for i,(a,b) in enumerate(faces,1):
        p=ray[i]
        assert cross(a,b,p)==0 and dot(sub(p,a),sub(p,b))<0
        r=reflection(ray[i-1],a,b)
        assert cross(r,p,ray[i+1])==0 and dot(sub(p,r),sub(ray[i+1],p))>0
        trace.append(image(p))
        if i!=3:mirrors.append((a,b))
    trace.append(image(G))
    # The large patch is the parallelogram of macrotriangles
    # with axial vertices A + i*(12,0) + j*(6,6), -4 <= i,j <= 4.
    def axial(p):
        j=F(p[1],6)
        return (F(p[0]+6-6*j,12),j)
    assert all(-4<i<4 and -4<j<4 for i,j in map(axial,trace))
    assert trace[0]!=trace[-1]
    for k in (1,2,4,5):
        assert cross(trace[k-1],trace[k],trace[k+1])==0
        assert dot(sub(trace[k],trace[k-1]),sub(trace[k+1],trace[k]))>0
    assert all(v.denominator==1 for p in (trace[0],trace[-1]) for v in axial(p))
    return trace[0],trace[3],trace[-1]
if __name__=='__main__':print(check())
