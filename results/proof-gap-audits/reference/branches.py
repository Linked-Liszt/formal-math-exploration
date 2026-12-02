"""Exact two-snapshot exception test, using independent unit-circle indeterminates.

P maps volumes to the two stacked detector windows. Include every support
constraint (append zero target coordinates to a branch if needed).
Coordinates are integral pairs. Fixed-mask projections and snapshot entries are exact algebraic numbers.
"""
from itertools import product
import sympy as s
if __package__:
    from .scalars import scalar, integer
else:
    from scalars import scalar, integer



def _point(point):
    return tuple(integer(v, "snapshot coordinate") for v in point)


def _adjoint(expr, phases):
    return s.conjugate(expr).xreplace({s.conjugate(z): 1/z for z in phases if isinstance(z,s.Symbol)})


def _zero(value, phases=()):
    if phases:
        numerator = s.cancel(value).as_numer_denom()[0]
        return all(scalar(c) == 0 for c in s.Poly(numerator, *phases).coeffs())
    return scalar(value) == 0


def _same_outer(a, b, phases):
    return all(_zero(x*_adjoint(y, phases)-u*_adjoint(v, phases), phases)
               for x,u in zip(a,b) for y,v in zip(a,b))


def _constraints(P):
    rows = P.applyfunc(scalar).T.nullspace(iszerofunc=_zero)
    return s.Matrix.hstack(*rows).T if rows else s.zeros(0, P.rows)


def _branch_test(N, A, B, u, v, phases):
    """Return (generically compatible, generically violates common phase).
    A,B are the original projections in the comparison windows.
    For the second output assume common nonzero DC and unitary branches.
    """
    a, b = N[:,:len(u)]*u, -N[:,len(u):]*v
    fits = _same_outer(a,b,phases)
    trivial = _same_outer(u,A,phases) and _same_outer(v,B,phases)
    return fits, fits and not trivial


def _branches(coords, values, mask):
    """All non-wrapping translations and translated twins fitting coords."""
    values = [scalar(v, "snapshot") for v in values]
    support = [p for p,value in zip(coords,values) if value != 0]
    if not support:
        raise ValueError('expected nonzero DC')
    data = dict(zip(coords,values))
    for sign in (1,-1):
        for t in coords:
            shift = tuple(t[j]-sign*support[0][j] for j in (0,1))
            out = {}
            for p in support:
                q = tuple(sign*p[j]+shift[j] for j in (0,1))
                if q not in mask:
                    break
                val = data[p]*mask[p]
                out[q] = (val if sign==1 else _adjoint(val,mask.values()))/mask[q]
            else:
                yield sign,shift,s.Matrix([out.get(q,0) for q in coords])


def exceptional(P, coords, A, B):
    """Enumerate the bad branches for prescribed equal f/g snapshot shifts."""
    coords = tuple(map(_point, coords))
    A, B = A.applyfunc(scalar), B.applyfunc(scalar)
    P = P.applyfunc(lambda x:scalar(x,"projection"))
    if A == B:
        return []
    phases = s.symbols('z:'+str(len(coords)), nonzero=True)
    mask = dict(zip(coords,phases))
    N = _constraints(P)
    return [(h[:2], k[:2]) for h,k in product(_branches(coords,A,mask),
                                                _branches(coords,B,mask))
            if _branch_test(N,A,B,h[2],k[2],phases)[1]]


def axial_full_exception(A, B):
    """Closed-form test on odd, centered, fully supported axial snapshots.
    Each dictionary is indexed by (u,z) with shared coordinates.
    """
    A, B = ({_point(p): scalar(v, "snapshot") for p,v in m.items()} for m in (A,B))
    n=s.integer_nthroot(len(A),2)[0]
    I=range(-(n//2),n//2+1)
    if n<3 or n%2==0 or set(A)!=set(product(I,repeat=2)) or A.keys()!=B.keys():
        raise ValueError('expected two centered odd square arrays')
    A, B = ({q: scalar(v, "snapshot") for q,v in table.items()} for table in (A,B))
    if not all(A.values()) or not all(B.values()) or _zero(sum(A.values())):
        raise ValueError('full support and nonzero DC required')
    diff={q:B[q]-A[q] for q in A}
    if any(not _zero(sum(diff[u,z] for u in I)) for z in I):
        raise ValueError('inconsistent axial marginals')
    return any(not _zero(v) for v in diff.values()) and all(
        _zero(v) if z else _zero(v+diff[-u,0]) for (u,z),v in diff.items())


def lift_branch(P, u, v):
    """At a fixed mask, return one fitting volume, or None for an impossible pair."""
    P, u, v = (m.applyfunc(lambda x: scalar(x,name)) for m,name in
               ((P,"projection"), (u,"first snapshot"), (v,"second snapshot")))
    N = _constraints(P)
    a, b = N[:,:len(u)]*u, -N[:,len(u):]*v
    pivot = next((i for i,value in enumerate(b) if not _zero(value)), None)
    c = a[pivot]/b[pivot] if pivot is not None else s.S.One
    if not _zero(c*s.conjugate(c)-1) or any(not _zero(x-c*y) for x,y in zip(a,b)):
        return None
    target = u.col_join((c*v).applyfunc(scalar))
    reduced, pivots = P.row_join(target).rref(iszerofunc=_zero)
    solution = s.zeros(P.cols,1)
    for row,col in enumerate(pivots):
        solution[col] = scalar(reduced[row,-1])
    return solution
