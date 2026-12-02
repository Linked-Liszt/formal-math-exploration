"""Exact indefinite decomposition in dimension three, for small algebraic inputs.
The input is a Hermitian-lift matrix with exact real algebraic entries.
"""
import sympy as sp
from .scalars import scalar, _flag

def _hermitian(v):
    H=sp.diag(*list(v[:3]))
    k=3
    for u in range(3):
        for j in range(u+1,3):
            H[u,j]=v[k]+sp.I*v[k+1]
            H[j,u]=v[k]-sp.I*v[k+1]
            k+=2
    return H

def _nonzero(expr):
    # A pencil root already has a defining polynomial and an isolating interval.
    # Test rational functions there by polynomial divisibility, avoiding a
    # second minimal polynomial for the (often enormous) Schur complement.
    roots = expr.atoms(sp.CRootOf)
    if len(roots) == 1:
        root, = roots
        t = sp.Dummy()
        numerator = sp.together(expr.xreplace({root:t})).as_numer_denom()[0]
        f = sp.Poly(numerator, t, extension=True)
        g = sp.Poly.from_list(root.poly.all_coeffs(), t)
        if f.rem(g).is_zero:
            return False
        if f.gcd(g).degree() == 0:
            return True
    return scalar(expr) != 0


def _split(H):
    # Isotropic standard axes may need to be combined for the first pivot.
    E=[sp.eye(3)[:,j] for j in range(3)]
    candidates=E+[E[j]+c*E[k] for j in range(3) for k in range(j) for c in (1,sp.I)]
    def quadratic(v):
        return (v.H*H*v)[0]
    for v in candidates:
        a=quadratic(v)
        if _nonzero(a):
            break
    else:
        raise ArithmeticError('failed to isolate a nonzero Hermitian pivot')
    u=H*v/sp.sqrt(abs(a))
    # H - Hvv*H/(v*Hv) has rank one and the opposite sign.
    b=H*v
    R=H-b*b.H/a
    for j in range(3):
        c=R[j,j]
        if _nonzero(c):
            return u,R[:,j]/sp.sqrt(abs(c))
    raise ArithmeticError('expected an indefinite rank-two direction')

def three_site(L,need_pair=True):
    need_pair = _flag(need_pair, "need_pair")
    L=L.applyfunc(lambda x:scalar(x,"pencil coefficient"))
    basis=[_hermitian(v) for v in L.nullspace(iszerofunc=lambda x:scalar(x)==0)]
    k=len(basis)
    if not k:
        return True,True,None
    dets=[scalar(h.det()) for h in basis]
    if k==1 and dets[0]!=0:
        return True,True,None
    # dim Pker≤1, or a nonzero cubic cuts its dimension below two.
    generic=True if k<=2 or (k==3 and any(d!=0 for d in dets)) else (False if k>=4 else None)
    if not need_pair:
        return generic,False,None
    for d,h in zip(dets,basis):
        if d==0:
            return generic,False,_split(h)
    t=sp.Dummy('t',real=True)
    pencil=basis[0]*t+basis[1]
    f=sp.Poly(pencil.det().expand(),t,extension=True)
    root=next(r for r in f.all_roots(radicals=False) if r.is_real)
    return generic,False,_split(pencil.subs(t,root))
