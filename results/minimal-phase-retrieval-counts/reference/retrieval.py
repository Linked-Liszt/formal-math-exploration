"""Exact sufficient tests for real even-dimensional and complex two-qubit designs.
Matrix entries and readings are rational in the real model and Gaussian rational in the complex model.
"""
from itertools import combinations, product

import sympy as s
if __package__:
    from .scalars import scalar, integer
else:
    from scalars import scalar, integer



def projection_family(k):
    """Return 4k-2 rational rank-k projectors in real dimension 2k (k >= 2)."""
    k=integer(k,"projector rank")
    if k < 2:
        raise ValueError("k must be at least 2")
    nodes = [s.Integer(1), s.Integer(-1), s.I, -s.I]
    for j in range(2, 2*k):
        nodes.append(s.cancel((j+s.I)/(j-s.I)))
    family = []
    for t in nodes[:2*k-1]:
        for phase in (1, s.I):
            u = [s.expand_complex(phase*(int(l % k == 0)+(s.I-1)/k)
                                  * t**(l-1)).expand() for l in range(2*k-1)]
            family.append(_graph_matrix(k, u)/2)
    return family


def _graph_matrix(k, u):
    hankel = s.Matrix(k, k, lambda i,j: u[i+j])
    a, b = hankel.as_real_imag()
    reflection = a.row_join(-b).col_join((-b).row_join(-a))
    return reflection - k*s.re(u[1])*s.eye(2*k)


def paulis():
    one = {'I': s.eye(2), 'X': s.Matrix([[0,1],[1,0]]),
           'Y': s.Matrix([[0,-s.I],[s.I,0]]), 'Z': s.diag(1,-1)}
    return {a+b: s.kronecker_product(one[a],one[b]) for a,b in product(one,repeat=2)}


def _rows(matrices):
    return s.Matrix.vstack(*(a.reshape(1,len(a)) for a in matrices))


def certify(family, field):
    """Use exact rational/Gaussian-rational matrices. 'real' or 'complex' signals.
    Return (status, evidence). For collisions evidence contains column vectors x,y.
    For certificates the basis labels/order identify the theorem in PROOF.md.
    """
    if field not in ('real','complex') or not family:
        raise ValueError("provide a nonempty family and specify the signal field")
    family = [s.Matrix(a).applyfunc(lambda x: scalar(x,"matrix entry")) for a in family]
    n = family[0].rows
    for a in family:
        if a.shape != (n,n) or a != a.H or any(
                not all(z.is_Rational for z in v.as_real_imag()) for v in a):
            raise ValueError("expected exact Gaussian-rational Hermitian matrices")
        if field == 'real' and a != a.conjugate():
            raise ValueError("expected real symmetric matrices")
    L = _rows(family)
    rank = L.to_DM().rank()
    if field == 'real':
        if n >= 4 and n % 2 == 0:
            k = n//2
            basis = []
            for j, phase in product(range(2*k-1), (1,s.I)):
                u = [0]*(2*k-1)
                u[j] = phase
                basis.append(_graph_matrix(k,u))
            if L.col_join(_rows(basis)).to_DM().rank() == rank:
                return 'injective', ('polynomial graph', k)
        for u in s.eye(n).columnspace():
            null = s.Matrix.hstack(*(a*u for a in family)).T.nullspace()
            if null:
                v = null[0]
                return 'collision', (u+v,u-v)
    if field == 'complex' and n == 4:
        words = paulis()
        missing = [w for w,a in words.items() if w != 'II'
                   and L.col_join(_rows([a])).to_DM().rank() > rank]
        if all(words[u]*words[v] == -words[v]*words[u]
               for u,v in combinations(missing,2)):
            return 'injective', ('anticommuting omitted Paulis',missing)
        invisible = [a for w,a in words.items() if w != 'II'
                     and all(scalar((a*m).trace()) == 0 for m in family)]
        for a,b in combinations(invisible,2):
            if a*b == b*a:
                h = a+b
                vectors = []
                for val in (2,-2):
                    v = (h-val*s.eye(4)).nullspace()[0]
                    vectors.append(v/s.sqrt((v.H*v)[0]))
                return 'collision', tuple(vectors)
    common = s.Matrix.vstack(*family).nullspace()
    if common:
        return 'collision', (common[0],s.zeros(n,1))
    return 'unknown', None


def decode_projection_data(family, energies):
    """Invert the square construction on exact consistent rational readings.
    Returns one coefficient vector of a complex polynomial (ambiguity +/-).
    For real packing take real parts first, then imaginary parts.
    """
    family = [s.Matrix(a).applyfunc(lambda x: scalar(x,"matrix entry")) for a in family]
    energies = [scalar(e,"energy") for e in energies]
    if any(not e.is_Rational for e in energies):
        raise ValueError("energies must be rational")
    n = family[0].rows
    k = n//2
    if n != 2*k or k < 2 or len(energies) != len(family):
        raise ValueError("incompatible dimensions")
    linear = []
    for a in family:
        m = 2*a-s.eye(n)
        w = m[:k,:k] - s.I*m[k:,:k]
        u = [w[min(j,k-1), max(0,j-k+1)] for j in range(2*k-1)]
        if s.re(u[1]) != -s.Rational(1,k) or _graph_matrix(k,u) != 2*a:
            raise ValueError("matrix is outside the projection construction")
        linear.append([s.re(v) for v in u]+[-s.im(v) for v in u])
    sol, = s.linsolve((s.Matrix(linear),2*s.Matrix(energies)))
    if any(z.free_symbols for z in sol):
        raise ValueError("measurement coordinates are underdetermined")
    h = [sol[j]+s.I*sol[2*k-1+j] for j in range(2*k-1)]
    p = [s.S.Zero]*k
    degree = max((j for j in range(2,len(h)) if h[j]!=0), default=0)
    if degree % 2:
        raise ValueError("odd leading degree")
    r = degree//2
    p[r] = s.sqrt(h[2*r]).simplify()
    if r == 1:
        h[1] += k*(abs(h[0])+abs(h[2]))
    for j in reversed(range(r)):
        middle = sum(p[i]*p[r+j-i] for i in range(j+1,r))
        p[j] = s.simplify((h[r+j]-middle)/(2*p[r]))
    x = s.Matrix([s.re(v) for v in p]+[s.im(v) for v in p])
    if any(scalar((x.T*a*x)[0]-e)!=0 for a,e in zip(family,energies)):
        raise ValueError("inconsistent energies")
    return p
