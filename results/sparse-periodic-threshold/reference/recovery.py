"""Exact support lookup and diffraction twins. Examples use full N-vectors.

classify_support uses physical genericity (real and imaginary parts). example
constructs both signals; it does not assert every prescribed weight has a twin.
coset_reflection and reverse_block can also transform supplied weights.
Periods, site indices and coset parameters are integral. Correlations use exact algebraic weights.
"""
import csv
from functools import cache
from itertools import combinations
from math import gcd
from pathlib import Path
import sympy as sp
if __package__:
    from .scalars import scalar, integer, _flag
else:
    from scalars import scalar, integer, _flag


if __package__:
    from .literal import CHARTS, parallelogram, singleton_graph, witness
else:
    from literal import CHARTS, parallelogram, singleton_graph, witness


def checked(n,sites):
    n = integer(n, "n")
    sites=tuple(integer(i,"site index") for i in sites)
    if type(n)!=int or n<1 or any(type(i)!=int or not 0<=i<n for i in sites):
        raise ValueError('Expected site indices in the specified period.')
    if len(set(sites))!=len(sites):
        raise ValueError('Repeated site.')
    return tuple(sorted(sites))


def _canonical(n,s):
    return min((tuple(sorted((u*(i-a))%n for i in s)) for a in s
                for u in range(1,n+1) if gcd(n,u)==1),default=())


@cache
def table():
    with Path(__file__).resolve().parents[1].joinpath('supports.csv').open() as f:
        return {(int(r['N']),tuple(map(int,r['S'].split()))):r for r in csv.DictReader(f)}


@cache
def max_period():
    return max(n for n,s in table())


def _subgroup(n,s):
    if not s:
        return n,()
    step=gcd(n,*(i-s[0] for i in s))
    return step,tuple((i-s[0])//step for i in s)


def classify_support(n,sites,field='real',known=False):
    """Return True/False for a certified cell, None outside scope."""
    known = _flag(known, "known")
    n=integer(n,"period")
    s=checked(n,sites)
    if field not in ('real','complex','complex-holomorphic'):
        raise ValueError('Unknown field.')
    r=table().get((n,_canonical(n,s))) if n<=max_period() else None
    if field=='complex-holomorphic':
        if r:
            return {'yes':True,'no':False,'?':None}[r['hol_known' if known else 'hol_unknown']]
        if len(s)<=2:
            return classify_support(n,s,'complex',known)
        step,sub=_subgroup(n,s)
        if step>1:
            reduced=classify_support(n//step,sub,field,known)
            if reduced is False or (known and reduced is True):
                return reduced
        diffs=[min(b-a,n-b+a) for a,b in combinations(s,2)]
        if len(s)==3 and n%2==0 and n//2 in diffs:
            return False
        if any(classify_support(n,s,f,known) is False for f in ('real','complex')):
            return False
        if known and (parallelogram(n,s,diffs) or singleton_graph(n,s,diffs)):
            return True
        if len(s)==3 and len(set(diffs))==3:
            return True
        return None
    if r:
        code=r[field+('_known' if known else '_unknown')]
        if code!='?':
            return code in ('small','rank','prior-yes')
    if len(s)<=2:
        return not (len(s)==2 and field=='complex' and 2*(s[1]-s[0])==n)
    diffs=[min(b-a,n-b+a) for a,b in combinations(s,2)]
    excess=len(diffs)-len(set(diffs))
    if len(s)>=3*excess+4:
        return True
    if len(s)<=4 and 1+len(set(diffs))>len(s):
        return True
    if len(set(diffs))==len(diffs) and (field=='real' or n%2 or n//2 not in diffs):
        return True
    if len(set(diffs))+1<len(s):
        return False
    if known:
        # A connected nonbipartite graph of isolated pair products fixes scalings.
        if singleton_graph(n,s,diffs,allow_diameter=field=='real'):
            return True
    if n%6==0 and n>=18 and len(s)==9:
        q=n//6
        blocks=_blocks_of(n,s,q)
        full=[i for i,b in enumerate(blocks) if len(b)==6]
        partial=[i for i,b in enumerate(blocks) if len(b)==3]
        if full and partial and 2*(partial[0]-full[0])%q:
            b=blocks[partial[0]]
            if _canonical(6,tuple(j//q for j in b))==(0,1,3):
                return known
    for q in _divisors(n):
        blocks=_blocks_of(n,s,q)
        partial=[b for b in blocks if 0<len(b)<n//q]
        full={i for i,b in enumerate(blocks) if len(b)==n//q}
        for a in range(q):
            if ({(a-i)%q for i in full}==full and any((a-i)%q!=i for i in full)
                and all((a-b[0])%q==b[0]%q for b in partial)
                and (field=='real' or len(partial)<=1)):
                return False
        if len(partial)==1 and any(len(b)==n//q for b in blocks):
            b=partial[0]
            if any(2*(i-b[0])%n for i in b):
                if not known or any({(a-i)%n for i in b}==set(b) for a in range(n)):
                    return False
    return None


def _divisors(n):
    return [q for q in range(1,n) if n%q==0]


def _blocks_of(n,s,q):
    return [[i for i in s if i%q==r] for r in range(q)]


def corr(x):
    x = [scalar(v,"weight") for v in x]
    return tuple(scalar(sum(a*sp.conjugate(x[(i+d)%len(x)]) for i,a in enumerate(x)))
                 for d in range(len(x)))


def inequivalent(x,y):
    """Inputs have equal energy. Test proportionality to every intrinsic image."""
    x,y = ([scalar(v,"weight") for v in seq] for seq in (x,y))
    n=len(x)
    i=next((j for j,b in enumerate(y) if b),None)
    if i is None:
        return any(x)
    for u in (-1,1):
        for a in range(n):
            v=[x[(a+u*j)%n] for j in range(n)]
            if u==-1:
                v=[sp.conjugate(w) for w in v]
            if v[i] and all(scalar(b*v[i]-w*y[i])==0 for b,w in zip(y,v)):
                return False
    return True


def coset_reflection(x,q,a):
    """Reflect the quotient (coset means) about j -> a-j. Real weights."""
    q, a = integer(q, "q"), integer(a, "a")
    x = [scalar(v,"weight") for v in x]
    n=len(x)
    if q not in _divisors(n):
        raise ValueError('q must divide N properly.')
    means=[sum(x[i::q])/sp.Integer(n//q) for i in range(q)]
    return [w+means[(a-i)%q]-means[i%q] for i,w in enumerate(x)]


def reverse_block(x,q,r,c):
    """Reverse/conjugate one coset, at within-block index j -> c-j.
    Multiply all blocks by the same unit-modulus Fourier response.
    Requires an invertible partial polynomial. Exact SymPy inputs.
    """
    q, r, c = integer(q, "q"), integer(r, "r"), integer(c, "c")
    x = [scalar(v,"weight") for v in x]
    n=len(x)
    if q not in _divisors(n) or not 0<=r<q:
        raise ValueError('Invalid coset.')
    h=n//q
    b=x[r::q]
    bp=[sp.conjugate(b[(c-j)%h]) for j in range(h)]
    mat=sp.Matrix(h,h,lambda i,j:b[(i-j)%h])
    g=mat.inv()*sp.Matrix(bp)
    return [sp.expand(sum(g[j]*x[(i-j*q)%n] for j in range(h))) for i in range(n)]


def vacancy_twins(q):
    """Positive eight-site pair in period 3q, q>=6; the hole changes coset."""
    q = integer(q, "q")
    if type(q)!=int or q<6:
        raise ValueError('q must be at least six.')
    x=[0]*(3*q)
    y=x.copy()
    for residue,b,c in [(0,(0,9,12),(14,5,2)),(1,(14,5,2),(0,9,12)),
                        (3,(3,3,3),(3,3,3))]:
        x[residue::q]=b
        y[residue::q]=c
    return x,y


def example(n,sites,field='real',known=False):
    """Return (x,y) for a failed cell; a constructed example, not inversion of data."""
    known = _flag(known, "known")
    n=integer(n,"period")
    s=checked(n,sites)
    if classify_support(n,s,field,known) is not False:
        raise ValueError('A certified failure is required.')
    if field=='complex-holomorphic':
        shape=_canonical(n,s)
        if (n,shape) in CHARTS:
            return witness(n,shape,s,known)
        step,sub=_subgroup(n,s)
        if step>1 and classify_support(n//step,sub,field,known) is False:
            out=[]
            for vector in example(n//step,sub,field,known):
                full=[0]*n
                for i,w in enumerate(vector):
                    full[(s[0]+step*i)%n]=w
                out.append(full)
            return tuple(out)
        if len(s)==3:
            for i,j in combinations(s,2):
                if 2*(j-i)==n:
                    m=next(iter(set(s)-{i,j}))
                    x,y=[0]*n,[0]*n
                    x[i],x[j],x[m]=3,4*sp.I,10
                    y[i],y[j],y[m]=6,8*sp.I,5
                    return x,y
        physical='complex' if classify_support(n,s,'complex',known) is False else 'real'
        return example(n,s,physical,known)
    row=table().get((n,_canonical(n,s)),{})
    if row.get(field+('_known' if known else '_unknown'))=='slice':
        return slice_witness(n,s,compressed_slice(n,s))
    x=[sp.Integer(3)**j if j in s else 0 for j in range(n)]

    def accept(x,y):
        t={i for i,v in enumerate(y) if v}
        return (len(t)==len(s) and (not known or t==set(s))
                and inequivalent(x,y) and corr(x)==corr(y))

    # A zero-DC midpoint gives a dependent Jacobian row when D <= k.
    distances={min((i-j)%n,(j-i)%n) for i in s for j in s}
    if len(s)>=3 and len(distances)<=len(s):
        u=[0]*n
        for j,i in enumerate(s[:-1]):
            u[i]=2**j
        u[s[-1]]=-sum(u)
        for v in _polar_kernel(u,s):
            scale=sp.Integer(3)*(1+max(map(abs,v)))
            a=[b+c/scale for b,c in zip(u,v)]
            b=[b-c/scale for b,c in zip(u,v)]
            if accept(a,b):
                return a,b
    for q in _divisors(n):
        h=n//q
        blocks=_blocks_of(n,s,q)
        partial=[r for r,b in enumerate(blocks) if 0<len(b)<h]
        if len(partial)==1 and any(len(b)==h for b in blocks):
            for c in range(h):
                y=reverse_block(x,q,partial[0],c)
                if accept(x,y):
                    return x,y
        if not partial:
            if field=='complex':
                means=[sum(x[j::q])/sp.Integer(h) for j in range(q)]
                y=[w+(sp.I-1)*means[i%q] for i,w in enumerate(x)]
                if accept(x,y):
                    return x,y
            if h>=3:
                skew=sp.Matrix(h,h,lambda i,j:int((i-j)%h==1)-int((j-i)%h==1))
                rotate=(2*sp.eye(h)-skew).inv()*(2*sp.eye(h)+skew)
                y=x.copy()
                for j in range(q):
                    y[j::q]=list(rotate*sp.Matrix(x[j::q]))
                if accept(x,y):
                    return x,y
        for a in range(q):
            y=coset_reflection(x,q,a)
            if accept(x,y):
                return x,y
        if h==2 and not partial:
            # In the difference channel use orthogonal midpoint perturbations.
            r=[j for j,b in enumerate(blocks) if b]
            for i in r:
                u=[int(j==i)-int(j==i+q) for j in range(n)]
                for w in _polar_kernel(u,r,anti=q):
                    base=[1000+x[j%q]+u[j] if j%q in r else 0 for j in range(n)]
                    a=[v+b for v,b in zip(base,w)]
                    b=[v-b for v,b in zip(base,w)]
                    if accept(a,b):
                        return a,b
    raise ArithmeticError('No example from the implemented constructions.')


def _polar_kernel(u,s,anti=None):
    n=len(u)
    def coeff(i,d):
        return u[(i+d)%n]+u[(i-d)%n]
    mat=sp.Matrix([[coeff(i,d)-(coeff(i+anti,d) if anti else 0)
                    for i in s] for d in range(n//2+1)])
    for vector in mat.nullspace():
        w=[0]*n
        for i,v in zip(s,vector):
            w[i]=v
            if anti:
                w[i+anti]=-v
        yield w


def compressed_slice(n,s):
    """Find a real subspace W of block contrasts with <=dim W varying data."""
    n = integer(n, "period")
    s = tuple(integer(i, "site") for i in s)
    k=len(s)
    permutations=[]
    for step in (-1,1):
        for shift in range(n):
            t=[(step*i+shift)%n for i in s]
            if set(t)==set(s):
                order=[s.index(i) for i in t]
                for sign in (-1,1):
                    mat=sp.eye(k)[order,:]*sign-sp.eye(k)
                    if not mat.is_zero_matrix:
                        permutations.append(mat)
    for q in _divisors(n):
        full=[r for r,b in enumerate(_blocks_of(n,s,q)) if len(b)==n//q]
        for p in _divisors(q):
            basis=[]
            for a in range(p):
                members=[r for r in full if r%p==a]
                for r in members[1:]:
                    basis.append([int(i%q==r)-int(i%q==members[0]) for i in s])
            if not basis:
                continue
            W=sp.Matrix(basis).T
            blocks=[]
            for i in s:
                blocks.append(sp.Matrix([[int((j+d)%n==i)+int((j-d)%n==i)
                                          for j in s] for d in range(n//2+1)])*W)
            if sp.Matrix.hstack(*blocks).rank()>W.cols:
                continue
            if all(W.row_join(m).rank()>W.cols for m in permutations):
                return W
    return None


def slice_witness(n,s,W):
    W = W.applyfunc(lambda v: scalar(v, "contrast coefficient"))
    n = integer(n, "period")
    s = tuple(integer(i, "site") for i in s)
    from random import Random
    rng=Random(149)
    orth=sp.Matrix.hstack(*W.T.nullspace())
    for _ in range(5):
        midpoint=orth*sp.Matrix([rng.randrange(1,50) for _ in range(orth.cols)])
        u=dict(zip(s,midpoint))
        J=sp.Matrix([[u.get((i+d)%n,0)+u.get((i-d)%n,0) for i in s]
                     for d in range(n//2+1)])
        for free in (J*W).nullspace():
            v=W*free
            a,b=[0]*n,[0]*n
            for i,m,w in zip(s,midpoint,v):
                a[i],b[i]=m+w,m-w
            if all(a[i] and b[i] for i in s) and inequivalent(a,b) and corr(a)==corr(b):
                return a,b
    raise ArithmeticError('No nonsymmetric full-support midpoint found.')


def analyze(n,sites,field='real',known=False):
    """Return (verdict, twin pair). None denotes an undecided verdict or no pair."""
    known = _flag(known, "known")
    n=integer(n,"period")
    s=checked(n,sites)
    unique=classify_support(n,s,field,known)
    return unique,example(n,s,field,known) if unique is False else None
