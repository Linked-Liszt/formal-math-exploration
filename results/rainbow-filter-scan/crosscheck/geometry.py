"""Exact end-to-end chains, all-band failure control, exact aliases and strain check."""
from fractions import Fraction as Q
from itertools import product
from math import sqrt
import sympy as sp

C = Q('12.39842')/(2*Q('3.5668'))
V, W = (1000,211,115), (1000,110,110)
D = tuple(w-v for v,w in zip(V,W))
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def lines(weak=False):
    for f in product(range(-14,15),repeat=3):
        q = dot(f,f)
        if f <= (0,0,0) or C*C*q>625 or len({x%2 for x in f}) != 1:
            continue
        if f[0]%2 or sum(f)%4 == 0 or weak and all(f):
            yield f,q

def zero_on(a,b,c,l,h):
    ts = [l,h]
    if a and l < -b/(2*a) < h:
        ts.append(-b/(2*a))
    vals = [a*t*t+b*t+c for t in ts]
    return min(vals)<=0<=max(vals)

def full_map(end):
    # x² along the normalized chord. Stationarity of the signed projection
    # gives a linear numerator. Also include its zeros for unsigned extrema.
    m,b,d = dot(V,V),dot(V,D),dot(D,D)
    ranges=[]
    for f,q in lines():
        p,r=dot(f,V),dot(f,D)
        ts=[Q(0),end]
        for num,den in [(-p,r),(p*b-r*m,r*b-p*d)]:
            if den and 0<Q(num,den)<end:
                ts.append(Q(num,den))
        vals=[(p+r*t)**2/(q*q*(m+2*b*t+d*t*t)) for t in ts]
        lo,hi=max(min(vals),(C/25)**2),min(max(vals),(C/5)**2)
        if lo<=hi:
            ranges.append((lo,hi))
    cursor=(C/25)**2
    gaps=[]
    for lo,hi in sorted(ranges):
        if lo>cursor:
            gaps.append((cursor,lo))
        cursor=max(cursor,hi)
    if cursor<(C/5)**2:
        gaps.append((cursor,(C/5)**2))
    print("full map",end,len(ranges),"intervals;",len(gaps),"gaps")
    return gaps


def design():
    assert not full_map(Q(1))
    assert full_map(Q(199,200))
    bands = []
    for f,q in lines():
        if q <= 60 and dot(f,V)*dot(f,W):
            e = [C*C*q*q*dot(u,u)/dot(f,u)**2 for u in (V,W)]
            bands.append((min(e),max(e),f))
    edge = Q(25)
    chain = []
    ties = []
    while edge < 625:
        lo,hi,f = max((b for b in bands if b[0]<=edge<b[1]),key=lambda b:b[1])
        if lo == edge:
            ties.append((edge,chain[-1],f))
        edge = hi
        chain.append(f)
    print("ascending chain",len(chain),chain)
    print("exact chain contacts (keV)",[(sqrt(e),f,g) for e,f,g in ties])
    assert len(chain)==18
    # The normalized chord traverses the same great circle. With t=199/200
    # the remaining angle is <= .005*|V|²/|W|² of the whole (angular
    # speed = |V x W|/|V+tD|² and the norm decreases throughout).
    assert dot(W,D)<0 and Q(dot(V,V),200*dot(W,W)) < Q(1,100)
    for e,f,g in ties:
        for h,q in lines():
            p,r = dot(h,V),dot(h,D)
            a = e*r*r-C*C*q*q*dot(D,D)
            b = 2*(e*p*r-C*C*q*q*dot(V,D))
            c = e*p*p-C*C*q*q*dot(V,V)
            if zero_on(a,b,c,Q(0),Q(199,200)):
                break
        else:
            print("99% scan misses E^2 =",e,"E =",sqrt(e))
            return
    raise AssertionError("no exact contact failure witness")

def narrow():
    # v is R_x(-angle)(0,Y,Z); projection times (1+t²) in beam units.
    Y,Z = 1000,1001
    for e in (Q(4,Y),Q(4,Z),Q(8,Y),Q(8,Z)):
        assert 25 < C*C*(Y*Y+Z*Z)*e*e < 625
        hits = []
        for (h,k,l),q in lines(True):
            b0,b1 = k*Y+l*Z,2*(k*Z-l*Y)
            for sign in (-1,1):
                target = sign*q/e
                a,b,c = -b0-target,b1,b0-target
                rad = Q(1,10**6)
                if c == 0:
                    hits.append((h,k,l))
                    assert abs(b)>abs(a)*rad or b==0 and a
                else:
                    # Strict triangle test suffices here, throughout closed arc.
                    assert abs(c)>abs(b)*rad+abs(a)*rad**2
        assert hits
        print("narrow",e,"all labels at zero",hits)

def cone():
    axis=(831,472,309)
    for h in ((1,1,-1),(1,-1,1),(3,3,-3),(3,-3,3)):
        u=Q(abs(dot(h,axis)),dot(h,h))
        margin=min(abs(u-Q(abs(dot(f,axis)),q)) for f,q in lines(True) if f!=h)
        m=dot(axis,axis)
        assert margin**2>Q(4*m,10**10)
        assert (C/25+Q(1,10**5))**2 < u*u/m < (C/5-Q(1,10**5))**2
        print("cone separation",h,float(margin)/sqrt(m))

def simple():
    # Rational quartic from squaring the signed energy condition. t=tan(theta/2).
    # Isolate EVERY real root with rational endpoints. Use bounds on |g|/q
    # at two isolated roots to rule out rivals without an equality tolerance.
    t=sp.symbols('t')
    def coeffs(f):
        x,y,z=f
        return (11*x+52*y+6*z, 2*(-52*x+11*y), -11*x-52*y+6*z)
    def hits(E):
        found=[]
        for f,q in lines():
            if C*C*q>E**2: continue
            a,b,c=coeffs(f)
            poly=sp.Poly((E*(a+b*t+c*t*t))**2-2861*(C*q*(1+t*t))**2,t)
            for (lo,hi),mult in poly.intervals(eps=sp.Rational(1,10**20),
                                                 inf=0,sup=sp.Rational(1,19)):
                found.append((Q(lo),Q(hi),f))
        return sorted(found)
    p=hits(7)
    q=hits(21)
    print("simple hits at 7,21",p,len(q))
    assert len(p)==2 and len(q)>2
    assert all(one[1]<two[0] for roots in (p,q) for one,two in zip(roots,roots[1:]))
    def intervals(lo,hi):
        result=[]
        for f,n in lines():
            a,b,c=coeffs(f)
            mid=a+b*lo+c*lo**2
            err=(abs(b)+2*abs(c)*hi)*(hi-lo)
            low=max(0,abs(mid)-err)/((1+hi**2)*n)
            high=(abs(mid)+err)/((1+lo**2)*n)
            if high**2*625>=C*C*2861 and low**2*25<=C*C*2861:
                result.append((low,high,f))
        return result
    A,B = [intervals(lo,hi) for lo,hi,_ in p]
    pairs=[(f,g) for a,b,f in A for c,d,g in B if max(a,c)<=min(b,d)]
    def mult(f,n): return tuple(n*x for x in f)
    assert set(pairs)=={(mult(p[0][2],n),mult(p[1][2],n)) for n in (1,3)}
    print("unique surviving assignment pairs",pairs)
    dozen=hits(12)
    assert len(dozen)==6 and all(x[1]<y[0] for x,y in zip(dozen,dozen[1:]))
    A,B=[intervals(lo,hi) for lo,hi,_ in dozen[:2]]
    # Distinct, certainly in-window energies for each singleton.
    for ranges in (A,B):
        inside=sorted((l,h) for l,h,_ in ranges if l*l*625>C*C*2861 and h*h*25<C*C*2861)
        assert inside[0][1]<inside[-1][0]
    pairs=[(f,g) for a,b,f in A for c,d,g in B if max(a,c)<=min(b,d)]
    assert pairs==[(dozen[0][2],dozen[1][2])]
    print("12 keV, first pair",pairs)

def strain():
    import numpy as np
    from scipy.spatial.transform import Rotation
    from scipy.linalg import polar
    a=np.array([3.,2.,-1.]); a/=np.linalg.norm(a)
    u=np.array([1.,3.,2.]); u/=np.linalg.norm(u)
    f=np.array([3,1,-1])
    F=np.array([[1,.13,-.01],[.05,.98,.08],[.03,.04,1.02]])
    def beam(t): return Rotation.from_rotvec(-t*a).apply(u)
    def energy(t): return float(C)*dot(f,f)/abs(f@beam(t))
    t=.32
    assert 5<energy(t)<25
    def tensors(time):
        _,U=polar(F*energy(t)/energy(time))
        return U-np.eye(3),(U.T @ U-np.eye(3))/2
    U=tensors(t)[0]+np.eye(3)
    rate=(f @ np.cross(beam(t),a))/(f@beam(t))
    for step in (1e-3,1e-4,1e-5):
        diff=(np.array(tensors(t+step))-np.array(tensors(t-step)))/(2*step)
        err=np.max(np.abs(diff-rate*np.array([U,U@U])),axis=(1,2))
        print("strain",energy(t),rate,step,*err)
    assert max(err)<1e-9

if __name__=='__main__':
    design()
    simple()
    cone()
    narrow()
    strain()
