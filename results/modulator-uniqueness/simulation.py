"""Independent mpmath relay, lifted singular values and local reconstructions, 80 digits."""
from mpmath import mp
from reference.certificates import CASES
from reference.designs import lanes
mp.dps=80

def frame(n,s,d,chirp=False):
    w=mp.expj(2*mp.pi/n)
    A=mp.matrix(n,s)
    for k in range(n):
        for j in range(s):
            A[k,j]=sum(w**(k*l)*d[l]*(mp.expj(mp.pi*(l-j)**2/n) if chirp else w**(-l*j))
                       for l in range(n))/n
    return A

def lift(A):
    cols=[]
    for u in range(A.cols):
        cols.append([abs(A[k,u])**2 for k in range(A.rows)])
    for u in range(A.cols):
        for v in range(u+1,A.cols):
            z=[mp.sqrt(2)*A[k,u]*A[k,v].conjugate() for k in range(A.rows)]
            cols.extend(([w.real for w in z],[-w.imag for w in z]))
    return mp.matrix(cols).T

def certify_local(A):
    # Fix the phase by making the first site positive real. Start near the true object.
    s=A.cols
    true=mp.matrix([mp.mpf(j+1)/(j+3) for j in range(2*s-1)])
    def vector(t):
        return mp.matrix([t[0]]+[mp.mpc(t[2*j-1],t[2*j]) for j in range(1,s)])
    def data(t):
        return A*vector(t)
    y=[abs(z)**2 for z in data(true)]
    t=true+mp.matrix([mp.mpf('.005')]*(2*s-1))
    for _ in range(7):
        f=data(t)
        J=mp.matrix(A.rows,2*s-1)
        for k,z in enumerate(f):
            J[k,0]=2*(z.conjugate()*A[k,0]).real
            for j in range(1,s):
                c=2*z.conjugate()*A[k,j]
                J[k,2*j-1],J[k,2*j]=c.real,-c.imag
        step=mp.lu_solve(J.T*J,J.T*mp.matrix([abs(z)**2-y[k] for k,z in enumerate(f)]))
        t-=step
    assert mp.norm(t-true)<mp.mpf('1e-65')

def plate(ph):
    return [mp.mpc(a,b)/c for a,b,c in ph]

def demo():
    for n,s,extra,ph in CASES:
        A=frame(n,s,plate(ph))
        certify_local(A)
        values=mp.svd_r(lift(A),compute_uv=False)
        if n>=s*s and values[values.rows-1]>mp.mpf('1e-70'):
            print(n,s,'full-lift minimum',mp.nstr(values[values.rows-1],26))
    for word in ['002022220020','2202222220020020']:
        A=frame(len(word),4,[1j**int(d) for d in word],True)
        certify_local(A)
        if len(word)==16:
            print('binary Fresnel lifted minimum',mp.nstr(mp.svd_r(lift(A),compute_uv=False)[15],26))
    certify_local(frame(16,5,[1j**int(e) for e in '0020222200202202'],True))
    # The shifted plate sends the input through a phase ramp, without relabelling bins.
    n=7; d=list(map(lambda j:mp.expj(mp.mpf(j*j)/3),range(n)))
    x=mp.matrix([1,2+3j])
    E=mp.expj(2*mp.pi/n)
    f=frame(n,2,d)*x
    g=frame(n,2,d[-1:]+d[:-1])*mp.matrix([1,(2+3j)*E])
    assert max(abs(g[j]-E**j*f[j]) for j in range(n))<mp.mpf('1e-70')
    # A polynomial/pinhole example, s=3. Reconstruct a field with two surviving
    # sites on four open holes, the boundary case of the theorem.
    n=17;B=[1,2,4,8];w=mp.expj(-2*mp.pi/n)
    z1,z2=w**B[0],w**B[1]
    x=mp.matrix([z1*z2,-z1-z2,1])
    z=[sum(x[t]*w**(b*t) for t in range(3)) for b in B]
    I=[abs(sum(a*w**(j*b) for b,a in zip(B,z)))**2 for j in range(n)]
    for i in range(4):
        for j in range(i):
            prod=sum(y*w**(-k*(B[i]-B[j])) for k,y in enumerate(I))/n
            assert abs(prod-z[i]*z[j].conjugate())<mp.mpf('1e-70')
    # Exact sharp gain attained by a pair supported on two object sites.
    for s in (2,3,4):
        h=[mp.mpc(complex(z)) for z in lanes(s)]
        # Use exact rational scaling even when not representable as a double.
        h=[mp.mpc(round(z.real*8*(s-1)),round(z.imag*8*(s-1)))/(8*(s-1)) for z in h]
        A=mp.matrix([[h[(j-t)%len(h)] for t in range(s)] for j in range(len(h))])
        v=mp.svd_r(lift(A),compute_uv=False)
        assert abs(v[v.rows-1]-mp.mpf(2)/(8*(s-1))**2)<mp.mpf('1e-65')
    # Genuinely zero-padded 2x2 Fourier magnitude: phase factors coincide
    # on each reflection orbit. Coordinates are read here as a bivariate polynomial.
    d=[mp.expj(mp.sqrt(j+2)) for j in range(4)]
    u=[1,3,4,2]
    twin=[d[0]*d[3]*(d[3-j]*u[3-j]).conjugate()/d[j] for j in range(4)]
    assert abs(twin[0]-2)+abs(twin[3]-1)<mp.mpf('1e-70')
    for k in range(5):
        for l in range(5):
            phase=[mp.expj(2*mp.pi*(k*(j//2)+l*(j%2))/5) for j in range(4)]
            amp=lambda v:sum(e*f*z for e,f,z in zip(d,v,phase))
            assert abs(abs(amp(u))**2-abs(amp(twin))**2)<mp.mpf('1e-68')
    # For W=span(1), the de-masked twin of 1 has two different orbit phases
    # and leaves W. W=span((1,0,0,1),(0,1,1,0)) contains both orbit chunks.
    v=[(d[3-j]*d[j]).conjugate() for j in range(4)]
    assert abs(v[0]-v[3])+abs(v[1]-v[2])<mp.mpf('1e-70') and abs(v[0]-v[1])>mp.mpf('.01')
    # Continuous shear lanes evaluated for an L² field on [0,1), including wrap.
    def field(t):
        return (1+t)*mp.expj(t*t) if 0<=t<1 else 0
    alpha=mp.sqrt(2)-1
    for t in [mp.mpf(j)/13 for j in range(13)]:
        lag=alpha if t>=alpha else alpha-1
        a,b=field(t),field(t-lag)
        base=abs(a)**2+abs(b)**2
        cross=(abs(a+b)**2-base+1j*(abs(a+1j*b)**2-base))/2
        assert abs(cross-a*b.conjugate())<mp.mpf('1e-70')
    # Local recovery and all simulations are illustrations; identifiability comes from proof.
if __name__=='__main__':
    demo()
