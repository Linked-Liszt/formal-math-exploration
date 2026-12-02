"""80-decimal ideal measurements, independent of the planner's phase/acos inversion."""
import mpmath as mp
from verify import CHAIN, reflections
mp.mp.dps=80
M=mp.mpf
C=M('12.39842')/(2*M('3.5668'))
eps=M('1e-65')
V=mp.matrix([11,52,6])
u=V/mp.norm(V)
T=M(1)/19
F=list(reflections(25))


def energy(f,t):
    # t = tan(theta/2); explicit rotation matrix in diamond coordinates
    c=(1-t*t)/(1+t*t)
    s=2*t/(1+t*t)
    v=mp.matrix([[c,-s,0],[s,c,0],[0,0,1]])*u
    return C*sum(x*x for x in f)/abs(mp.fdot(v,f))


def roots(e):
    roots=[]
    for x,y,z in F:
        q=x*x+y*y+z*z
        p=x*u[0]+y*u[1]
        s=y*u[0]-x*u[1]
        for level in (C*q/e,-C*q/e):
            d=z*u[2]-level
            a,b,c=d-p,2*s,d+p
            if abs(a)<eps:
                ts=[-c/b] if abs(b)>eps else []
            else:
                discr=b*b-4*a*c
                ts=[] if discr<0 else [(-b+sig*mp.sqrt(discr))/(2*a) for sig in (-1,1)]
            for t in ts:
                if 0<=t<=T:
                    assert abs(energy((x,y,z),t)-e)<eps
                    if all(abs(t-r)>eps for r in roots):
                        roots.append(t)
    return sorted(roots)


def candidates(times):
    def vals(t):
        result=[]
        for f in F:
            try:
                v=energy(f,t)
            except ZeroDivisionError:
                continue
            if 5-eps<=v<=25+eps:
                result.append(v)
        return result
    remaining=vals(times[0])
    for t in times[1:]:
        current=vals(t)
        remaining=[v for v in remaining if any(abs(v-w)<eps for w in current)]
    return {mp.nstr(x,40) for x in remaining}


def run():
    v0,v1=(mp.matrix(d) for d in ((1000,211,115),(1000,110,110)))
    a0,a1=v0/mp.norm(v0),v1/mp.norm(v1)
    delta=mp.acos(mp.fdot(a0,a1))
    print("short scan (deg)",mp.nstr(mp.degrees(delta),18))
    spans=[]
    for f in F:
        if sum(x*x for x in f)>60 or any(mp.fdot(v,f)==0 for v in (v0,v1)):
            continue
        spans.append(sorted(C*sum(x*x for x in f)/abs(mp.fdot(v,f)) for v in (a0,a1)))
    assert all(any(l-eps<=M(j)/20<=h+eps for l,h in spans) for j in range(100,501))
    cursor=M(25)
    for f in CHAIN:
        lo,hi=sorted(energy(f,t) for t in (0,T))
        assert lo<cursor<hi
        cursor=lo
    assert cursor<5
    for e,n in [(5,1),(7,2),(12,6),(25,46)]:
        ts=roots(M(e))
        assert len(ts)==n
        if e in (7,12):
            found=candidates(ts[:2])
            expect=[7,21] if e==7 else [12]
            assert found=={mp.nstr(M(x),40) for x in expect}
        print(e,"keV:",n,"distinct angles")
    assert len(roots(M(21)))>2
    # A shortest geodesic to a 111 normal realizes the isolated-shell optimum.
    k=C*mp.sqrt(3)
    beta=[mp.acos(k/M(e)) for e in ('3.2','3.6')]
    for i in range(21):
        e=M('3.2')+M('.02')*i
        d=mp.acos(k/e)
        assert beta[0]-eps<=d<=beta[1]+eps and abs(k/mp.cos(d)-e)<eps
    print("isolated-shell optimum (deg)",mp.nstr(mp.degrees(beta[1]-beta[0]),18))
    # Two different indexed lines, each and its third harmonic on an isolated cone.
    a=mp.matrix([831,472,309]); a/=mp.norm(a)
    b=mp.matrix([-472,831,0]); b/=mp.norm(b)
    c=mp.matrix([a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]])
    def v(th):
        eta=M('0.00001')
        return (a+eta*(b*mp.cos(th)-c*mp.sin(th)))/mp.sqrt(1+eta**2)
    for f in ((1,1,-1),(1,-1,1)):
        t2=2*mp.atan2(-mp.fdot(c,f),mp.fdot(b,f)) % (2*mp.pi)
        e=C*3/abs(mp.fdot(v(0),f))
        for n in (1,3):
            for t in (0,t2):
                g=[n*x for x in f]
                assert abs(C*sum(x*x for x in g)/abs(mp.fdot(v(t),g))-n*e)<eps
        print("alias energies",mp.nstr(e,15),mp.nstr(3*e,15),"second angle",mp.nstr(t2,15))
    # A second mechanism gives rivals inside a narrow prior (index swap).
    for f in ((0,4,0),(4,4,0)):
        v=mp.matrix([0,1000,1001])
        v/=mp.norm(v)
        g=(f[0],f[2],f[1])
        e=C*sum(x*x for x in f)/abs(mp.fdot(f,v))
        alt=C*sum(x*x for x in g)/abs(mp.fdot(g,v))
        assert abs(alt/e-M(1000)/1001)<eps
    # Local propagation to direct right stretch U and Green strain.
    f=(1,1,-1); th=M('.05'); h=M('1e-25')
    def E(x):return energy(f,mp.tan(x/2))
    d=E(th+h)/E(th)-1
    rate=mp.diff(E,th)/E(th)
    U=mp.matrix([["1.02",".01","0"],[".01","1.01","0"],["0","0",".97"]])
    U1=U/(1+d)
    assert mp.norm((U1-U)/h+U*rate)<M('1e-23')
    assert mp.norm((U1**2-U**2)/(2*h)+U**2*rate)<M('1e-23')
    print("relative energy slope per radian",mp.nstr(rate,18))


if __name__=="__main__":
    run()
