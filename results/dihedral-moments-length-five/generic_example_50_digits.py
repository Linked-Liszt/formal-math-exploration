# Coordinator's check (2026-11-29) of lead FSG-07: at n = 5, do dihedral moments of order 1..3 determine a generic real
# signal up to the dihedral group? Brute force in real space, 50-digit arithmetic. No Fourier identities are trusted
# for the comparison; they are used only to construct the candidate y.
from mpmath import mp, mpf, mpc, exp, pi, arg, fabs, matrix
import itertools
mp.dps=50; n=5
def dft(x): return [sum(x[j]*exp(-2j*pi*j*k/n) for j in range(n)) for k in range(n)]
def idft(X): return [sum(X[k]*exp(2j*pi*j*k/n) for k in range(n))/n for j in range(n)]
def orbit(x): return [[x[(a+s*j)%n] for j in range(n)] for a in range(n) for s in (1,-1)]
def moments(x):
    O=orbit(x); T1=[sum(g[i] for g in O)/len(O) for i in range(n)]
    T2={(i,j):sum(g[i]*g[j] for g in O)/len(O) for i in range(n) for j in range(n)}
    T3={(i,j,k):sum(g[i]*g[j]*g[k] for g in O)/len(O) for i in range(n) for j in range(n) for k in range(n)}
    return T1,T2,T3
x=[mpf(3),mpf(-1),mpf(4),mpf(1),mpf(-5)]/mpf(1) if False else [mpf(v) for v in (3,-1,4,1,-5)]
X=dft(x); z,w=X[1],X[2]; phi=arg(z*z*w.conjugate()); psi=arg(z*w*w)
a=(2*phi-psi)/5; b=(-phi-2*psi)/5
Y=[X[0],abs(z)*exp(1j*a),abs(w)*exp(1j*b),abs(w)*exp(-1j*b),abs(z)*exp(-1j*a)]
yc=idft(Y); y=[v.real for v in yc]; print('max imaginary part of y:',max(fabs(v.imag) for v in yc))
print('x =',[int(v) for v in x]); print('y =',[mp.nstr(v,20) for v in y])
A,B=moments(x),moments(y)
d1=max(fabs(p-q) for p,q in zip(A[0],B[0])); d2=max(fabs(A[1][k]-B[1][k]) for k in A[1]); d3=max(fabs(A[2][k]-B[2][k]) for k in A[2])
print('max difference of moments, orders 1,2,3:',mp.nstr(d1,3),mp.nstr(d2,3),mp.nstr(d3,3))
print('distance from y to the dihedral orbit of x:',mp.nstr(min(max(fabs(p-q) for p,q in zip(g,y)) for g in orbit(x)),5))
# control: a different y (flip nothing but perturb) must change the third moment
y2=list(y); y2[0]+=mpf('0.01'); y2[1]-=mpf('0.01'); C=moments(y2)
print('control, perturbed y: third-moment difference',mp.nstr(max(fabs(A[2][k]-C[2][k]) for k in A[2]),3))
