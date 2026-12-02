"""Small holomorphic-density certificates and exact example weights.

The target for the tangent test can differ from the support of the concrete
witness. Both are stated explicitly. Real and imaginary parts below are exact
integers, including when encoded as Gaussian integer literals.
Chart inputs are exact integral periods, site indices and lags.
"""
if __package__:
    from .scalars import integer, _flag
else:
    from scalars import integer, _flag
from collections import Counter
from itertools import combinations
from math import gcd

# (intersection-chart target, witness target, source weights, target weights).
# Each of the first five chart targets is intrinsically equivalent to the source.
CHARTS = {
    (8, (0,1,2,4)): ((0,1,2,6), (0,1,2,6), (2,1,1+1j,1), (1,1,2+1j,1)),
    (8, (0,1,2,5)): ((0,1,4,7), (0,1,4,7), (1,1+1j,1,1), (1,1,1+1j,1)),
    (8, (0,1,3,4)): ((3,4,6,7), (3,4,6,7), (2,1,1,1+1j), (1,1,1,2+1j)),
    (9, (0,1,2,4)): ((1,3,4,5), (0,1,2,4), (3,8,15,-2), (6,16,3,-1)),
    (9, (0,1,3,6)): ((0,1,4,7), (0,1,4,7), (1-1j,2+6j,2j,2j), (1-3j,2+2j,-4j,-4j)),
    (9, (0,1,3,4)): ((0,2,4,6), (0,2,4,6), (2,-1,1-1j,1-1j), (1,-1+1j,2,1+1j)),
}


def motions(n, s, t):
    n = integer(n, "period")
    s = tuple(integer(v, "s") for v in s)
    t = tuple(integer(v, "t") for v in t)
    for shift in range(n):
        for sign in (1,-1):
            if {(shift+sign*i)%n for i in s}==set(t):
                yield shift,sign


def parallelogram(n, s, lags):
    n = integer(n, "period")
    s = tuple(integer(v, "s") for v in s)
    lags = tuple(integer(v, "lags") for v in lags)
    if len(s)!=4 or len(set(lags))!=4 or any(2*d==n for d in lags):
        return False
    return any((sum(pair)-sum(set(s)-set(pair)))%n==0
               for pair in combinations(s,2))


def singleton_graph(n,s,lags,allow_diameter=False):
    allow_diameter = _flag(allow_diameter, "allow_diameter")
    n = integer(n, "period")
    s = tuple(integer(v, "s") for v in s)
    lags = tuple(integer(v, "lags") for v in lags)
    counts=Counter(lags)
    neighbors={i:[] for i in s}
    for (i,j),d in zip(combinations(s,2),lags):
        if counts[d]==1 and (allow_diameter or 2*d!=n):
            neighbors[i].append(j)
            neighbors[j].append(i)
    seen={s[0]:0}
    queue=[s[0]]
    odd=False
    while queue:
        i=queue.pop()
        for j in neighbors[i]:
            if j not in seen:
                seen[j]=1-seen[i]
                queue.append(j)
            elif seen[j]==seen[i]:
                odd=True
    return len(seen)==len(s) and odd


def certify(n, s, t):
    """Check the two projections of the same smooth chart, over Q."""
    n = integer(n, "period")
    s = tuple(integer(v, "s") for v in s)
    t = tuple(integer(v, "t") for v in t)
    import sympy as sp
    common=sorted(set(s)&set(t))
    union=sorted(set(s)|set(t))
    weights=dict(zip(common,(2,7,19,31)))
    if not common or s==t or any(all((a+e*i)%n==i for i in common)
                                 for a,e in motions(n,s,t)):
        return False
    lags=sorted({min((i-j)%n,(j-i)%n) for v in (s,t) for i in v for j in v})
    def matrix(ds,sign):
        return sp.Matrix([[weights.get((i+h)%n,0)+sign*weights.get((i-h)%n,0)
                           for i in union] for h in ds])
    real=matrix(lags,1)
    imag=matrix([h for h in lags if (2*h)%n],-1)
    if real.rank()!=real.rows or imag.rank()!=imag.rows:
        return False
    basis=real.nullspace()+imag.nullspace()
    if not basis:
        return False
    W=sp.Matrix.hstack(*basis)
    for sites in (s,t):
        rows=[union.index(i) for i in sites if i not in common]
        if W[rows,:].rank()!=len(rows):
            return False
    return True


def witness(n, canonical, sites, known):
    known = _flag(known, "known")
    n = integer(n, "period")
    canonical = tuple(integer(v, "canonical") for v in canonical)
    sites = tuple(integer(v, "sites") for v in sites)
    import sympy as sp
    if (n,canonical) not in CHARTS:
        raise ValueError("canonical support has no stored witness")
    _,target,x,y=CHARTS[n,canonical]
    convert=lambda z:int(z.real)+sp.I*int(z.imag)
    X=dict(zip(canonical,map(convert,x)))
    Y=dict(zip(target,map(convert,y)))
    if known and target!=canonical:
        motion = next(motions(n,canonical,target), None)
        if motion is None:
            raise ValueError("canonical support has no prescribed-site motion")
        shift,sign = motion
        Y={i:Y[(shift+sign*i)%n] for i in canonical}
        if sign==-1:
            Y={i:sp.conjugate(v) for i,v in Y.items()}
    # The same affine relabelling transports both measurement vectors.
    for u in range(1,n):
        if gcd(u,n)!=1:
            continue
        for a in sites:  # canonical contains zero
            if {(u*i+a)%n for i in canonical}==set(sites):
                out=[]
                for weights in (X,Y):
                    v=[0]*n
                    for i,w in weights.items():
                        v[(u*i+a)%n]=w
                    out.append(v)
                return tuple(out)
    raise ValueError('Support has a different affine shape.')
