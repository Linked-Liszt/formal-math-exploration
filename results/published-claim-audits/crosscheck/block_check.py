"""Cross-multiply the 17 repaired source formulas against the two-block derivation."""
import sympy as sp
from network import move

x = sp.symbols("a b c d e f g h i j k l m n o p q")
a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q = x
def half(v,w1,w2,r1,r2):
    M = sp.Matrix([[w1+r1+v,-v],[-v,w2+r2+v]])
    return M.det(),M.adjugate(),M.adjugate()*sp.Matrix([w1,w2])

dl,al,ul = half(g,h+b,a+l,n,m)
du,au,uu = half(j,i+d,e+k,o,p)
# Normalise changes by fixing the lower port increment to -q and
# cancelling the common mid-left/mid-right increment with the upper block.
s = (g*n*m+q*dl).expand()
t = i*j*k*s
bx,by = [(s-q*z).expand() for z in ul]
gx = g*h*l*q
tx,ty = [(t+gx*z).expand() for z in uu]
den = (t+gx*du).expand()
B = sp.Matrix([[h,0],[b,a],[0,l]])
U = sp.Matrix([[i,0],[d,e],[0,k]])
changes = -i*j*k*q*B*al*B.T + gx*U*au*U.T  # times t
assert changes[0,2].expand()==0
expected = [a*by/s,b*bx/s,c-changes[0,1]/t,d*tx/t,e*ty/t,f-changes[1,2]/t,
            bx*by/(n*m*s),h*bx/s,i*tx/t,j*tx*ty/(t*den),k*ty/t,l*by/s,
            by/(g*n),bx/(g*m),o*tx/den,p*ty/den,gx*o*p*j/den]
# Compare products of polynomial factors, canonicalized separately to
# avoid fully expanding products of large sums in 17 indeterminates.
def factors(expr):
    const, parts=sp.factor_list(expr)
    return const, {poly:exponent for poly,exponent in parts}
for letter,u,v in zip('ABCDEFGHIJKLMNOPQ',move(x,True),expected):
    un,ud=sp.fraction(sp.together(u))
    vn,vd=sp.fraction(sp.together(v))
    assert factors(un*vd)==factors(vn*ud),letter
print('17 block-derived conductances equal the repaired p. 25 formulas')
