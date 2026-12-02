# Coordinator (2026-11-29): numerical count of dihedral orbits sharing moments of orders 1..3 with a random real
# signal, n = 3..10. Unknowns are the Fourier phases (moduli are fixed by the power spectrum); for even n the middle
# coefficient is real and only its sign is free. Two solutions lie in one dihedral orbit iff their complex bispectra
# are equal or conjugate (generic signal). Floating point, multi-start: counts are lower bounds on the fibre size.
import numpy as np, itertools
from scipy.optimize import least_squares
def run(n,seed,starts=400):
    rng=np.random.default_rng(seed); x=rng.standard_normal(n); X=np.fft.fft(x); k=(n-1)//2
    th0=np.angle(X[1:k+1]); even=(n%2==0)
    trip=[(a,b,(-a-b)%n) for a in range(1,n) for b in range(a,n) if (-a-b)%n>=b and (-a-b)%n!=0]
    def phase(th,s,a):
        if even and a==n//2: return 0.0 if s>0 else np.pi
        return th[a-1] if a<=k else -th[n-a-1]
    def bis(th,s): return np.array([phase(th,s,a)+phase(th,s,b)+phase(th,s,c) for a,b,c in trip])
    s0=np.sign(X[n//2].real) if even else 1
    target=np.cos(bis(th0,s0)); ref=np.sin(bis(th0,s0)); sols=set()
    for s in ((1,-1) if even else (1,)):
        for _ in range(starts):
            r=least_squares(lambda th: np.cos(bis(th,s))-target, rng.uniform(-np.pi,np.pi,k), xtol=1e-15,ftol=1e-15,gtol=1e-15)
            if np.abs(r.fun).max()<1e-9:
                sg=np.sign(np.round(np.sin(bis(r.x,s))/np.where(np.abs(ref)>1e-12,ref,1),6)).astype(int)
                sols.add(min(tuple(sg),tuple(-sg)))
    return len(trip),len(sols)
for n in range(3,11):
    res=[run(n,seed) for seed in range(3)]
    print('n =',n,'| independent triples',res[0][0],'| orbits found for three random signals:',[r[1] for r in res])
