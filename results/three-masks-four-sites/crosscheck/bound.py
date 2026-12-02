"""A conservative rigorous lower stability bound; run with sympy."""
from itertools import combinations, combinations_with_replacement
import sympy as S
from four import A,K,z

# Equilibrate columns; bound the Frobenius norm by the sum of column norms.
basis = [K.diff(t) for t in z]
basis = [b/S.ceiling(b.norm()) for b in basis]
M = sum((a*b for a,b in zip(z,basis)),S.zeros(4))
triples = list(combinations(range(4),3))
polys = []
for i,rows in enumerate(triples):
    for cols in triples[i:]:
        det = M.extract(rows,cols).det().expand(complex=True)
        for f in det.as_real_imag():
            if f != 0:
                for t,u in combinations_with_replacement(z,2):
                    polys.append(S.Poly(t*u*f,*z))
mons = sorted({m for f in polys for m in f.monoms()})
mat = S.Matrix([[f.coeff_monomial(m) for f in polys] for m in mons])
# Pick a basis of columns and represent all four pure powers in it.
ind = mat.rref()[1]
B = mat[:,list(ind)]
targets = S.Matrix([[int(m[j]==5) for j in range(4)] for m in mons])
X = B.gauss_jordan_solve(targets)[0]
assert B*X == targets
C = S.ceiling(max(sum(abs(q) for q in X[:,j]) for j in range(4)))
# In Frobenius-orthonormal coordinates the row Gram matrix is A D^-1 A^T.
G = A*S.diag(*([1]*4+[S.Rational(1,2)]*12))*A.T
assert (G-S.eye(12)).is_positive_definite
print('C =',C,'certified alpha >= 1/sqrt(1 + (64*C)^2)')
# The rounded numerical pair, as Gaussian integers (common scaling cancels).
x = S.Matrix([-47882321,15979080+44636087*S.I,-15737895+28350890*S.I,
              -32868137+6788618*S.I])
y = S.Matrix([-41987087,-39859409-1178165*S.I,63061097-7654128*S.I,
              3813346+2040771*S.I])
from four import row
delta = x*x.H-y*y.H
residuals = [(r*delta*r.H)[0].expand() for s in range(3)
             for k in range(4) for r in [row(s,k)]]
ratio2 = sum(q*q for q in residuals)/delta.norm()**2
assert ratio2 < S.Rational(125079083,10**9)**2
print('certified alpha < 0.125079083')

# Arithmetic endpoint only of the separate six-site spinor obstruction.
u = S.symbols('u')
theta = 4 - 3*u**2 + 3*u**3 - 3*u**4/2
assert S.rem(theta*(2+u)**6-256*(1+u)**3,u**5,u) == 0
