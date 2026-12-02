"""Independent integer/rational certificates. Standard library, <50 MB."""
from fractions import Fraction as F
from itertools import product
from math import isqrt

C = F(1239842, 100000) / (2*F(35668, 10000))
V = (11,52,6)
CHAIN = [(2,0,2),(3,-3,3),(3,1,3),(1,-1,-3),(3,1,-1),(3,1,1),
         (2,-4,-2),(2,4,-2),(3,3,-1),(3,3,1),(2,-2,0),(1,-1,1),
         (1,-3,-1),(1,3,-1),(2,2,0),(1,-1,-1),(1,1,-1)]


def dot(v,w):
    return sum(x*y for x,y in zip(v,w))


def allowed(f):
    return (len(set(x%2 for x in f))==1 and (f[0]%2 or sum(f)%4==0))


def reflections(high, include_weak=False):
    n=int(high/C)
    for f in product(range(-n,n+1),repeat=3):
        extra=include_weak and all(x and x%2==0 for x in f)
        if f>(0,0,0) and (allowed(f) or extra) and dot(f,f)*C*C<=high**2:
            yield f


def design():
    # Squared energies remove the common irrational normalizer.
    end = ((180*V[0]-19*V[1])/F(181),(19*V[0]+180*V[1])/F(181),V[2])
    assert dot(V,V)==dot(end,end)
    cursor=F(25)**2
    for f in CHAIN:
        assert allowed(f)
        a,b=dot(f,V),dot(f,end)
        assert a*b>0
        k=(C*dot(f,f))**2*dot(V,V)
        lo,hi=sorted((k/(a*a),k/(b*b)))
        assert lo<=cursor<=hi
        cursor=lo
    assert cursor<=25
    print("17 endpoint intervals cover [5,25] keV")


def short_design():
    # Endpoint signs may be opposite; |projection| is continuous in either case.
    start,end=(1000,211,115),(1000,110,110)
    spans=[]
    for f in reflections(25):
        q=dot(f,f)
        if q>60 or not all(dot(f,v) for v in (start,end)):
            continue
        spans.append(sorted(C*C*q*q*dot(v,v)/dot(f,v)**2 for v in (start,end)))
    cursor=F(625)
    used=0
    while cursor>25:
        cursor=min(l for l,h in spans if l<cursor<=h)
        used+=1
    assert used==18
    print("18 endpoint intervals cover [5,25] on the shorter great-circle scan")


def ceilroot(n):
    return isqrt(n-1)+1 if n else 0


def lower_bound(include_weak=False):
    # Cover the cubic chamber by dyadic squares. On each, bound *every* pole
    # reachable within 0.037 rad of an arbitrary midpoint in the square.
    scale=10**9
    fs=[(*f,dot(f,f)) for f in reflections(9,include_weak)]
    low=(C/9*scale).__ceil__()
    high=(C/5*scale).__floor__()
    def excluded(n,i,j):
        # Centre (1,i/n,j/n), half side 1/n; normalized chart speed <=1.
        m=n*n+i*i+j*j
        root=isqrt(m*scale**2)
        # r = 37/1000 + 3/(2n) >= scan half-angle + chart angular radius.
        rn,rd=37*n+1500,1000*n
        den=2*rd*rd
        spans=[]
        for x,y,z,q in fs:
            p=abs(n*x+i*y+j*z)
            # Upper Taylor remainder, units sqrt(m) times dot product.
            drift=2*rd*rn*ceilroot(m*q-p*p)+rn*rn*ceilroot(m*q)
            l=max(0,(p*den-drift)*scale**2//(den*q*(root+1)))
            h=-(-((p*den+drift)*scale**2)//(den*q*root))
            if l<=high and h>=low:
                spans.append((l,h))
        cursor=low
        for l,h in sorted(spans):
            if l>cursor:
                return True
            cursor=max(cursor,h)
        return cursor<high
    nodes=0
    stack=[(2,1,1)]
    while stack:
        n,i,j=stack.pop()
        if j-1>i+1:  # misses z<=y
            continue
        nodes+=1
        if not excluded(n,i,j):
            assert n<2**17, (i/n,j/n)
            stack.extend((2*n,2*i+dy,2*j+dz) for dy,dz in product((-1,1),repeat=2))
    print(f"all scans of length <=0.074 rad excluded by [5,9]; {nodes} chamber boxes")


def fixed_axis_exclusion(include_weak=False):
    rad,high=46,12
    # rad / 1000 is half the excluded rotation in radians.
    S=10**8
    lo=(S*C/high).__ceil__();hi=(S*C/5).__floor__()
    fs=[(f,dot(f,f),ceilroot(dot(f,f)*S*S)) for f in reflections(high,include_weak)]
    def uncovered(ranges):
        cur=lo
        for x,y in sorted(ranges):
            if x>cur: return True
            cur=max(cur,y)
        return cur<hi
    def base(n,i,j):
        m=n*n+i*i+j*j
        rt=isqrt(m*S*S)
        rows=[]
        for f,q,sqrtq in fs:
            p=abs(n*f[0]+i*f[1]+j*f[2])
            l=p*S*S//((rt+1)*q)
            h=p*S*S//(rt*q)+1
            # bound |f.u - f.u0| for the midpoint chart.
            d=(3*ceilroot((q*m-p*p)*S*S)*S//(2*n*rt)+1
               +9*sqrtq//(8*n*n)+1)
            # displacement beyond the midpoint: fixed-axis second derivative <= |f|.
            d+=rad*rad*sqrtq//2000000+1
            d=d//q+1
            l-=d;h+=d
            free=rad*sqrtq//(1000*q)+1
            if l-free<=hi and h+free>=lo:rows.append((f,q,sqrtq,l,h,free))
        return rows
    def check(n,i,j,N,k,ch,rows):
        if ch==0:
            v=(-i*N-j*k,n*N,n*k)
        else:
            v=(-i*k-j*N,n*k,n*N)
        vnorm=isqrt(dot(v,v)*S*S)
        ranges=[]
        for f,q,sqrtq,l,h,free in rows:
            # 2/n + 3/(2N) bounds angular error of the tangent chart.
            slope=abs(dot(f,v))*S*S//vnorm+1
            slope+=sqrtq*(4*N+3*n)//(2*n*N)+1
            drift=min(free,rad*slope//(1000*q)+1)
            if h+drift>=lo and l-drift<=hi:ranges.append((l-drift,h+drift))
        return uncovered(ranges)
    nodes=0
    stack=[(2,1,1,1,0,ch,None) for ch in (0,1)]
    while stack:
        n,i,j,N,k,ch,rows=stack.pop()
        if j-1>i+1:continue
        nodes+=1
        if rows is None:rows=base(n,i,j)
        if check(n,i,j,N,k,ch,rows):continue
        assert n<=32768, "unresolved direction box"
        if 1000*N>=rad*n:
            stack.extend((2*n,2*i+di,2*j+dj,N,k,ch,None) for di,dj in product((-1,1),repeat=2))
        else:
            stack.extend((n,i,j,2*N,2*k+dk,ch,rows) for dk in (-1,1))
    print(f"no fixed-axis scan <=0.092 rad; weak lines={include_weak}; {nodes} boxes")


def alias():
    a=(831,472,309)
    m=dot(a,a)
    targets=((1,1,-1),(1,-1,1))
    for f in targets:
        for k in (1,3):
            g=tuple(k*x for x in f)
            q=dot(g,g)
            # Across a 1e-5 cone, reciprocal coordinate |u.f|/q
            # shifts by <=1e-5/|f| < 1e-5. Multiply by sqrt(m).
            for h in reflections(25,include_weak=True):
                if h!=g:
                    diff=abs(F(abs(dot(a,g)),q)-F(abs(dot(a,h)),dot(h,h)))
                    assert diff**2>4*m*F(1,10**10)
            # Exact inequalities with +/-1e-5 in reciprocal-coordinate space
            assert F(dot(a,g)**2,m*q*q)>(C/25+F(1,10**5))**2
            assert F(dot(a,g)**2,m*q*q)<(C/5-F(1,10**5))**2
    print("four isolated branches across the entire cone; admissible energies in window")


if __name__=="__main__":
    design()
    short_design()
    lower_bound()
    lower_bound(include_weak=True)
    fixed_axis_exclusion()
    fixed_axis_exclusion(include_weak=True)
    alias()
