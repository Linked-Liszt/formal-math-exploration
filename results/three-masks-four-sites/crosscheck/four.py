"""Exact direct-intensity and projective chart checks. Run with sympy."""
from itertools import combinations
import sympy as S

n = 4
p = (1, 1, S.I, 1+S.I)
def row(s, k, probe=p):
    return S.Matrix([[probe[(j-s)%4]*(-S.I)**(k*j) for j in range(4)]])

def data(x, shifts, probe=p):
    return [abs((row(s,k,probe)*x)[0])**2 for s in shifts for k in range(4)]

e, f = S.eye(4)[:,1], S.eye(4)[:,2]
assert data(e,range(2)) == data(f,range(2)) == [1]*8
assert data(e,[2]) == [2]*4 and data(f,[2]) == [1]*4
assert data(e,range(3),(1,1,S.I,-S.I)) == data(f,range(3),(1,1,S.I,-S.I))

# Six real and six imaginary upper triangle entries after the four diagonals.
v = S.symbols('h:16', real=True)
H = S.diag(*v[:4])
for k,(i,j) in enumerate(combinations(range(n),2)):
    H[i,j] = v[4+k] + S.I*v[10+k]
    H[j,i] = S.conjugate(H[i,j])
obs = [(r*H*r.H)[0].expand() for s in range(3) for k in range(4)
       for r in [row(s,k)]]
A = S.Matrix(obs).jacobian(v)
basis = A.nullspace()
assert len(basis) == 4
z = S.symbols('z:4', real=True)
param = sum((a*b for a,b in zip(z,basis)),S.zeros(16,1))
K = H.subs(dict(zip(v,param)))
print('K =',K)
# For rank <= 2 every cofactor vanishes, hence also all derivatives of det K.
F = K.det(method='domain-ge').expand()
derivatives = [F.diff(t) for t in z]
for j in range(4):
    patch = dict.fromkeys(z[:j],0)
    patch[z[j]] = 1
    eq = [g.subs(patch) for g in derivatives]
    if j < 3:
        G = S.groebner(eq,*z[j+1:],domain=S.QQ,order='grevlex')
        assert list(G) == [1]
    else:
        assert any(eq)
    print('empty chart',j)
