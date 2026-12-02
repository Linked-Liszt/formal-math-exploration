"""Exact single-plate decisions. See README for supported inputs and tri-state results.
Grids and shifts are integral. Plate, propagator and object entries are exact algebraic numbers.
"""
from dataclasses import dataclass
from itertools import product
from math import prod
import sympy as sp
from .certificates import certify
from .generic import split_fiber
from .scalars import scalar, integer, _flag

@dataclass
class Result:
    generic: bool | None
    uniform: bool | None
    pair: tuple | None = None
    reason: str = ''

def fourier(shape):
    shape = tuple(integer(v, "dimension") for v in shape)
    sites=list(product(*(range(k) for k in shape)))
    return sp.Matrix([[sp.expand_complex(sp.exp(-2*sp.pi*sp.I*sum(
        sp.Rational(j*t,n) for j,t,n in zip(a,b,shape)))) for b in sites] for a in sites])/sp.sqrt(len(sites))

def _axes(value, name):
    try:
        entries = iter(value)
    except TypeError:
        entries = (value,)
    return tuple(integer(v, name) for v in entries)


def _inputs(grid,support,P,Q,plate):
    shape = _axes(grid, "grid dimension")
    if not shape or any(type(k) is not int or k<1 for k in shape):
        raise ValueError('grid dimensions must be positive integers')
    n=prod(shape)
    S=[integer(i,"support index") for i in support]
    if not S or len(set(S))!=len(S) or any(not isinstance(j,int) or not 0<=j<n for j in S):
        raise ValueError('use distinct row-major support indices')
    d=sp.Matrix(plate).applyfunc(lambda x: scalar(x,"plate entry"))
    if d.shape!=(n,1) or d.has(sp.Float):
        raise ValueError('supply one exact plate entry per pixel')
    relay=isinstance(P,str) and P in ('fourier','fresnel') and isinstance(Q,str) and Q=='inverse_fourier'
    if relay and P=='fresnel' and (len(shape)!=1 or n%2):
        raise ValueError('fresnel shorthand requires an even 1-D grid')
    if not relay:
        P,Q=sp.Matrix(P).applyfunc(lambda x: scalar(x,"P entry")),sp.Matrix(Q).applyfunc(lambda x: scalar(x,"Q entry"))
        if P.shape!=(n,n) or Q.cols!=n or Q.rows<1 or P.has(sp.Float) or Q.has(sp.Float):
            raise ValueError('incompatible or inexact propagators')
    return shape,n,S,d,relay,P,Q

def _triple(z):
    a,b=sp.re(z),sp.im(z)
    if not (a.is_Rational and b.is_Rational):
        return None
    c=sp.ilcm(a.q,b.q)
    return int(c*a),int(c*b),int(c)

def _matrix(shape,S,d,relay,P,Q):
    if relay:
        use_chirp=P=="fresnel"
        P=fourier(shape)
        Q=P.H
        if use_chirp:
            C=sp.diag(*(sp.exp(sp.pi*sp.I*j*j/len(d)) for j in range(len(d))))
            P=C*P*C
    return (Q*sp.diag(*d)*P[:,S]).applyfunc(sp.simplify)

def analyze(grid,support,P,Q,plate,*,seconds=2,solver=True):
    """P,Q may be exact matrices or 'fourier','inverse_fourier'. Witness in S order.
    None means undecided, including on timeout. seconds applies per optional query.
    """
    solver = _flag(solver, "solver")
    shape,n,S,d,relay,P,Q=_inputs(grid,support,P,Q,plate)
    s=len(S)
    generic=None
    if relay:
        ph=[_triple(z) for z in d]
        if all(t is not None for t in ph):
            # Avoid bad denominators; a bad modular image never proves a negative.
            try:
                if n>=s*s-4 and certify(n,s,ph,shape=shape,support=S,chirp=P=="fresnel"):
                    return Result(True,True,reason='uniform modular lift certificate')
                if 5<=s<=6 and s*s-13<=n<s*s:
                    from .quotient import hilbert
                    dims=hilbert(n,s,ph,shape,S,chirp=P=="fresnel")
                    if dims[-1]==0:
                        return Result(True,True,reason='graded quotient certificate')
                extra=4*s-4-n
                if 0<extra and s<=4 and n>=2*s and certify(n,s,ph,extra,shape,S,chirp=P=="fresnel"):
                    generic=True
                if P=="fourier" and generic is None and s<=10 and n>=2*s:
                    if split_fiber(n,s,ph,shape,S):
                        generic=True
            except ValueError as exc:
                if 'invertible' not in str(exc):
                    raise
        chars={sp.S.One:'0',sp.I:'1',-sp.S.One:'2',-sp.I:'3'}
        word=''.join(chars.get(z,'?') for z in d)
        if P=="fourier" and shape==(n,) and S==list(range(s)) and ((s==3 and n in (6,7)) or (s==4 and 8<=n<=11)) and word=='10203333103'[:n]:
            from .transverse import check
            return Result(generic,False,check(n),'isolated algebraic pair, certified Arb enclosures')
        if generic and not solver and s>3:
            return Result(True,None,reason='certified generic fiber')
    A=_matrix(shape,S,d,relay,P,Q)
    return analyze_frame(A,generic=generic,seconds=seconds,solver=solver)

def analyze_frame(A,*,generic=None,seconds=2,solver=True):
    solver = _flag(solver, "solver")
    if generic is not None:
        generic = _flag(generic, "generic")
    A=sp.Matrix(A).applyfunc(lambda x: scalar(x,"frame entry"))
    n,s=A.shape
    if A.has(sp.Float) or any(z.is_algebraic is not True for z in A):
        raise ValueError('expected exact algebraic frame')
    null=A.nullspace(iszerofunc=lambda z: scalar(z)==0)
    if null:
        return Result(False,False,(sp.zeros(s,1),null[0]),'linear nullspace')
    # Basis coordinates of H are diagonal entries and real/imaginary upper triangle.
    rows=[]
    for j in range(n):
        a=list(A.row(j))
        entries=[sum(part**2 for part in z.as_real_imag()) for z in a]
        for u in range(s):
            for v in range(u+1,s):
                c=a[u]*sp.conjugate(a[v])
                entries.extend((2*sp.re(c),-2*sp.im(c)))
        rows.append(entries)
    L=sp.Matrix(rows)
    if n>=s*s and L.rank(iszerofunc=lambda z: scalar(z)==0)==s*s:
        return Result(True,True,reason='full Hermitian lift')
    if s==2:
        v=L.nullspace(iszerofunc=lambda z: scalar(z)==0)[0]
        H=sp.Matrix([[v[0],v[2]+sp.I*v[3]],[v[2]-sp.I*v[3],v[1]]])
        pair=[]
        for lam,_,basis in H.eigenvects():
            vec=basis[0]
            pair.append(vec*sp.sqrt(abs(lam)/(vec.H*vec)[0]))
        return Result(False,False,tuple(pair),'indefinite two-site kernel')
    if s==3:
        from .pencil import three_site
        g,u,pair=three_site(L)
        if g is not None or not solver or generic is not None:
            return Result(generic if generic is not None else g,u,pair,'three-site Hermitian pencil')
    if n<2*s:
        generic=False
    if solver:
        from .real_solver import verdict
        uniform,computed,pair=verdict(A,generic is None,seconds)
        return Result(computed if generic is None else generic,uniform,pair,'real algebraic feasibility')
    return Result(generic,None,reason='outside fast certificates')

def partner(grid,support,P,Q,plate,x,*,seconds=5):
    """True if this x is unique, False and a partner if ambiguous, None on timeout."""
    shape,n,S,d,relay,P,Q=_inputs(grid,support,P,Q,plate)
    x=sp.Matrix(x).applyfunc(lambda x: scalar(x,"object entry"))
    if x.shape!=(len(S),1) or x.has(sp.Float) or any(z.is_algebraic is not True for z in x):
        raise ValueError('expected exact supported vector')
    A=_matrix(shape,S,d,relay,P,Q)
    from .real_solver import verdict
    unique,_,pair=verdict(A,False,seconds,x)
    return unique,pair[1] if pair else None

def shifted_fourier_partner(grid,support,x,shift):
    """Exact partner when the plate is translated by shift. Periodic Fourier relay."""
    shape = _axes(grid, "grid dimension")
    t = _axes(shift, "shift")
    if not shape or min(shape) < 1 or len(t) != len(shape):
        raise ValueError("shift needs one displacement per positive grid dimension")
    x = [scalar(v, "object entry") for v in x]
    sites=list(product(*(range(k) for k in shape)))
    S=[integer(i,"support index") for i in support]
    if len(S)!=len(x) or len(set(S))!=len(S) or any(not 0<=i<len(sites) for i in S):
        raise ValueError('incompatible support')
    return sp.Matrix([z*sp.exp(2*sp.pi*sp.I*sum(sp.Rational(j*v,n)
                     for j,v,n in zip(sites[i],t,shape))) for i,z in zip(S,x)])
