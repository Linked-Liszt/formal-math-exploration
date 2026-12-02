"""Multistart attack on the intensity map. Requires numpy and scipy."""
import numpy as np
from scipy.optimize import minimize

probe = [1,1,1j,1+1j]
A = np.array([[probe[(j-s)%4]*(-1j)**(k*j) for j in range(4)]
              for s in range(3) for k in range(4)])
def objective(v):
    x,y = v[:8].reshape(2,4) + 1j*v[8:].reshape(2,4)
    ax,ay = A@x,A@y
    r = abs(ax)**2 - abs(ay)**2
    H = np.outer(x,x.conj()) - np.outer(y,y.conj())
    den = np.vdot(H,H).real
    q = (r@r)/den
    g = 4*np.r_[A.conj().T@(r*ax)-q*(H@x),
                 -A.conj().T@(r*ay)+q*(H@y)]/den
    return q,np.r_[g.real,g.imag]

rng = np.random.default_rng(18937)
best, hits = np.inf, []
for j in range(512):
    res = minimize(objective,rng.normal(size=16),jac=True,method='BFGS',
                   options={'gtol':1e-10,'maxiter':800})
    q = np.sqrt(res.fun)
    hits.append(q)
    if q < best:
        best,v = q,res.x
    if (j+1)%64 == 0:
        print(j+1,best,flush=True)
print("within 1e-7:",sum(abs(q-best)<1e-7 for q in hits))
x,y = v[:8].reshape(2,4) + 1j*v[8:].reshape(2,4)
# Replace the factors by the spectral pair to eliminate their common component.
w,U = np.linalg.eigh(np.outer(x,x.conj())-np.outer(y,y.conj()))
w /= np.linalg.norm(w)
x,y = np.sqrt(w[-1])*U[:,-1],np.sqrt(-w[0])*U[:,0]
print(x,y,np.linalg.norm(abs(A@x)**2-abs(A@y)**2))
