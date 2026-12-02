"""Cyclotomic reduction and homogeneous Macaulay rank certificates. Small matrices.
Dimensions, support indices and Gaussian triples are integral. A phase word uses the digits 0 through 3.
"""
import itertools
import math
import random
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from .scalars import integer, scalar, _flag


def field_matrix(rows, p):
    rows = [[integer(x, "matrix entry") for x in row] for row in rows]
    p = integer(p, "p")
    return DomainMatrix.from_list(rows, sp.GF(p))


def factors(n, s, phases, shape=None, support=None, large=False, chirp=False):
    """Plate entries are Gaussian triples (a,b,c) denoting (a+i*b)/c."""
    large = _flag(large, "large")
    chirp = _flag(chirp, "chirp")
    shape = None if shape is None else tuple(integer(x, "shape") for x in shape)
    support = None if support is None else [integer(x, "support") for x in support]
    n = integer(n, "n")
    s = integer(s, "s")
    triples=[]
    for row in phases:
        a,b,c=(integer(v,"Gaussian triple coefficient") for v in row)
        if not c:
            raise ValueError("Gaussian triple denominator must be nonzero")
        g=math.gcd(a,b,c)*(1 if c>0 else -1)
        triples.append((a//g,b//g,c//g))
    phases=triples
    shape = shape or (n,)
    if not shape or min(shape) < 1 or math.prod(shape) != n or len(phases) != n:
        raise ValueError("shape and phases must match the grid size")
    sites = list(itertools.product(*(range(k) for k in shape)))
    support = list(range(s)) if support is None else support
    order = math.lcm(4,*shape,2*n if chirp else 1)
    p = next(q for q in itertools.count(((1000000000 if large else 96)//order)*order+1,order) if sp.isprime(q) and all(c%q for _,_,c in phases))
    generator = int(sp.primitive_root(p))
    i = pow(generator, (p-1)//4, p)
    ws = [pow(generator,(p-1)//k,p) for k in shape]
    def kernel(sign):
        d = [(a+sign*i*b)*pow(c, -1, p) % p for a,b,c in phases]
        if chirp:
            if len(shape)!=1 or n%2:
                raise ValueError("chirp requires one even cyclic dimension")
            root=pow(generator,(p-1)//(2*n),p)
            d=[v*pow(root,(sign*t*t)%(2*n),p)%p for t,v in enumerate(d)]
        def char(j,t):
            return math.prod(pow(w,(sign*a*b)%k,p) for w,k,a,b in zip(ws,shape,sites[j],sites[t]))%p
        return [sum(v*char(j,t) for t,v in enumerate(d))%p for j in range(n)]
    h, g = kernel(1), kernel(-1)
    def diff(j,u):
        return sites.index(tuple((a-b)%k for a,b,k in zip(sites[j],sites[u],shape)))
    return p, [[h[diff(j,u)] for u in support] for j in range(n)], [[g[diff(j,u)] for u in support] for j in range(n)]


def certify(n, s, phases, extra=0, shape=None, support=None, chirp=False):
    """Intersect with extra integer hyperplanes; prove empty projective slice."""
    chirp = _flag(chirp, "chirp")
    n = integer(n, "n")
    s = integer(s, "s")
    extra = integer(extra, "extra")
    p, A, B = factors(n,s,phases,shape,support,chirp=chirp)
    rows = [[a*b%p for a in u for b in v] for u,v in zip(A,B)]
    rng = random.Random(47)
    rows += [[rng.randrange(p) for _ in range(s*s)] for _ in range(extra)]
    basis = field_matrix(rows,p).nullspace().to_Matrix().tolist()
    if not basis:
        return True
    if s < 3 or len(basis)>4:
        return False
    variables = sp.symbols('u:'+str(len(basis)))
    H = sp.Matrix(s,s,lambda a,b: sum(t*v[a*s+b] for t,v in zip(variables,basis)))
    triples = list(itertools.combinations(range(s),3))
    cubics = [sp.Poly(H.extract(a,b).det(method='domain-ge'), *variables, modulus=p)
              for a in triples for b in triples]
    for degree in range(3,6):
        def powers(d):
            for sample in itertools.combinations_with_replacement(range(len(basis)),d):
                yield tuple(sample.count(j) for j in range(len(basis)))
        columns = {e:j for j,e in enumerate(powers(degree))}
        multiples = []
        for multiplier in powers(degree-3):
            for poly in cubics:
                row = [0]*len(columns)
                for e,c in poly.terms():
                    if not c:
                        continue
                    row[columns[tuple(a+b for a,b in zip(e,multiplier))]] = int(c)
                multiples.append(row)
        if len(multiples)>=len(columns) and field_matrix(multiples,p).rank()==len(columns):
            return True
    return False


def roots(word):
    if isinstance(word, str):
        if any(c not in "0123" for c in word):
            raise ValueError("word must consist of base-four digits")
        indices = list(map(int, word))
    else:
        indices = [integer(c, "word digit") for c in word]
        if any(c not in range(4) for c in indices):
            raise ValueError("word must consist of base-four digits")
    phases = [(1,0,1),(0,1,1),(-1,0,1),(0,-1,1)]
    return [phases[i] for i in indices]


def rational(t):
    t = scalar(t, "phase parameter")
    if not t.is_Rational:
        raise ValueError("phase parameter must be rational")
    return (1-t*t,2*t,1+t*t)


# n, support size, extra slicing hyperplanes, phase plate
CASES = [
 (5,2,0,roots('00011')),
 (7,2,0,roots('0002022')),
 (16,4,0,roots('0220200020000202')),
 (6,3,2,roots('102033')),
 (8,3,0,roots('12302110')),
 (8,4,4,roots('10203333')),
 (12,4,0,roots('211032132133')),
 (16,4,0,roots('1230112312302110')),
 (25,5,0,roots('1230112312302110321321331')),
 (36,6,0,roots('123011231230211032132133103323321330'))
]
if __name__=='__main__':
    for n,s,d,plate in CASES:
        print(n,s,d,certify(n,s,plate,d),flush=True)

