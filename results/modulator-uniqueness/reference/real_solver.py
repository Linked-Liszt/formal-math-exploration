"""Exact RCF fallback for matrices and supported vectors with algebraic entries. Timeout yields None.
The inputs are exact algebraic coefficients, Boolean query flags and a timeout in seconds.
"""
import sympy as sp
from .scalars import scalar, _flag


def verdict(A, want_generic, seconds, given=None):
    want_generic = _flag(want_generic, "want_generic")
    import z3
    A = A.applyfunc(lambda x:scalar(x,"frame coefficient"))
    if given is not None:
        given = given.applyfunc(lambda x:scalar(x,"object entry"))
    n,s=A.shape
    side=[]
    coefficients={}
    def real(a):
        a=sp.simplify(a)
        if a.is_Rational:
            return z3.RealVal(str(a))
        if a not in coefficients:
            # Select the specified real algebraic conjugate with isolating bounds.
            z=z3.FreshReal()
            t=sp.Dummy()
            poly=sp.Poly(sp.minpoly(a,t),t)
            if poly.degree()==1:
                return real(-poly.nth(0)/poly.nth(1))
            # same_root uses a separation bound for this square-free polynomial.
            # Its real intervals are ordered exactly as its real roots.
            for root, ((lo,hi), _) in zip(poly.real_roots(radicals=False), poly.intervals()):
                if poly.same_root(root, a):
                    break
            else:
                raise ValueError('cannot identify the real algebraic coefficient')
            if lo == hi:
                coefficients[a] = real(lo)
                return coefficients[a]
            expr=0
            for c in poly.all_coeffs():
                expr=expr*z+real(c)
            side.extend([expr==0,z>real(lo),z<real(hi)])
            coefficients[a]=z
        return coefficients[a]
    rows=[[(real(sp.re(z)),real(sp.im(z))) for z in A.row(j)] for j in range(n)]
    def vector():
        return [z3.FreshReal() for _ in range(2*s)]
    x,y=vector(),vector()
    def energy(row,v):
        re=sum(a*v[2*k]-b*v[2*k+1] for k,(a,b) in enumerate(row))
        im=sum(b*v[2*k]+a*v[2*k+1] for k,(a,b) in enumerate(row))
        return re*re+im*im
    def gram(v,j,k):
        a,b,c,d=v[2*j],v[2*j+1],v[2*k],v[2*k+1]
        return (a*c+b*d,b*c-a*d)
    different=[a!=b for j in range(s) for k in range(j+1)
               for a,b in zip(gram(x,j,k),gram(y,j,k))]
    amb=z3.And(z3.Or(different),*[energy(row,x)==energy(row,y) for row in rows])
    solver=z3.SolverFor('QF_NRA')
    solver.set(timeout=max(1,int(seconds*1000)))
    fixed=[] if given is None else [v==real(c) for v,c in zip(x,[a for z in given for a in (sp.re(z),sp.im(z))])]
    solver.add(*side,*fixed,amb)
    result=solver.check()
    if result==z3.unsat:
        return True,True,None
    if result!=z3.sat:
        return None,None,None
    def algebraic(v):
        a=solver.model().eval(v,model_completion=True)
        if z3.is_rational_value(a):
            return sp.Rational(a.numerator_as_long(),a.denominator_as_long())
        t=sp.Symbol('t')
        poly=sum(int(str(c))*t**k for k,c in enumerate(a.poly()))
        return sp.CRootOf(poly,a.index()-1)
    def extract(v):
        return sp.Matrix([algebraic(v[2*k])+sp.I*algebraic(v[2*k+1]) for k in range(s)])
    pair=(extract(x),extract(y))
    if given is not None or not want_generic:
        return False,None,pair
    # The semialgebraic nonunique set has positive measure iff it has interior.
    # It is a cone, so any interior ball can be scaled to radius one.
    center=vector()
    ball=sum((u-v)*(u-v) for u,v in zip(x,center))<1
    query=z3.Tactic('qsat').solver()
    query.set(timeout=max(1,int(seconds*1000)))
    query.add(*side,z3.ForAll(x,z3.Implies(ball,z3.Exists(y,amb))))
    ans=query.check()
    return False, (True if ans==z3.unsat else False if ans==z3.sat else None),pair
