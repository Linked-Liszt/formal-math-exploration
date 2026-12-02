"""Independent small-period refinery. Run under the repository tools environment.
Argument is a period. Standard output is a per-period checkpoint.
"""
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import combinations, product
from math import gcd
from pathlib import Path
import csv
import os
import random
import subprocess
import sys

from flint import nmod_mat

P = 104729
HERE = Path(__file__).resolve().parents[1]
YES = {'prior-yes', 'rank', 'small'}
stats = Counter()


def mat(rows):
    return nmod_mat(rows, P)


def kernel(m):
    basis, dim = m.nullspace()
    return [tuple(int(basis[i,j]) for i in range(m.ncols())) for j in range(dim)]


def canon(n, s):
    return min((tuple(sorted((e*(i-b))%n for i in s)) for b in s for e in (1,-1)), default=())


def shape(n,s,u):
    return canon(n,tuple(u*i%n for i in s))


def sig(n,s):
    return tuple(sorted({min((i-j)%n,(j-i)%n) for i in s for j in s}))


def normal_matrix(n,t,h,cc):
    return mat([[h[(i-j)%n] if cc else h[(i-j)%n]+h[(j-i)%n] for j in t] for i in t])


@lru_cache(None)
def point(n,s,cc):
    k=len(s)
    rng=random.Random(332*n+sum(1<<i for i in s)+43*cc)
    a,b=([rng.randrange(1,P) for _ in s] for _ in range(2))
    if not cc:
        b=a
    jac=[[0]*(2*k if cc else k) for _ in range(n)]
    v=[0]*n
    for i,j in product(range(k),repeat=2):
        h=(s[i]-s[j])%n
        jac[h][i]+=b[j]
        jac[h][j+(k if cc else 0)]+=a[i]
        v[h]+=a[i]*b[j]
    m=mat(jac)
    rank=m.rank()
    normals=kernel(m.transpose())
    coeff=[rng.randrange(1,P) for _ in normals]
    h=tuple(sum(c*u[i] for c,u in zip(coeff,normals))%P for i in range(n))
    return rank, normals, v, h, normal_matrix(n,s,h,cc).rank()==k-1


@lru_cache(None)
def signature(n,s,cc):
    rng=random.Random(104+cc)
    h=[rng.randrange(P) for _ in range(n)]
    poly=normal_matrix(n,s,h,cc).charpoly()
    return frozenset(tuple(map(int,f.coeffs())) for f,_ in poly.factor()[1])


def degree_test(n,s,t,cc,c):
    """Restrict target rank-one matrices by all polar and linear data constraints.
    Use Singular Hilbert multiplicity of the homogeneous restricted minor ideal.
    """
    rank, normals, v, h, simple=point(n,s,cc)
    k=len(t)
    if rank != (2*k-1 if cc else k):
        return False
    if normal_matrix(n,t,h,cc).rank()==k and not c:
        return True
    M=[normal_matrix(n,t,h,cc) for h in normals]
    U=kernel(mat([row for H in M for row in H.transpose().tolist()]))
    V=kernel(mat([row for H in M for row in H.tolist()])) if cc else U
    if not U or not V:
        return True
    cols=[]
    indices=[]
    for i,u in enumerate(U):
        for j,w in enumerate(V):
            if not cc and j<i:
                continue
            data=[0]*n
            for a,b in product(range(k),repeat=2):
                data[(t[a]-t[b])%n]+=u[a]*w[b]+(U[j][a]*U[i][b] if not cc and i!=j else 0)
            indices.append((i,j))
            cols.append(data)
    assert v[0]%P
    K=kernel(mat([[(v[0]*w[d]-v[d]*w[0])%P for w in cols] for d in range(n)]))
    if len(K)<=1:
        if not K or c:
            return True
    # A matrix in the reduced linear space is a solution iff all its minors vanish.
    r=len(K)
    if r>16:
        return False
    Z=[[None]*len(V) for _ in U]
    for l,(i,j) in enumerate(indices):
        Z[i][j]='(' + '+'.join(f'{b[l]}*x{a}' for a,b in enumerate(K)) + ')'
        if not cc:
            Z[j][i]=Z[i][j]
    minors=[f'{Z[i][a]}*{Z[j][b]}-{Z[i][b]}*{Z[j][a]}'
            for i,j in combinations(range(len(U)),2) for a,b in combinations(range(len(V)),2)]
    if not minors:
        return False
    cmd=(f"ring R={P},("+','.join(f'x{i}' for i in range(r))+"),dp; ideal I="+
         ','.join(minors)+"; ideal G=std(I); dim(G); mult(G); quit;")
    env={**os.environ,'SINGULARHIST':os.devnull}
    out=subprocess.run(['Singular','-q'],input=cmd,text=True,capture_output=True,check=True,env=env)
    d,m=map(int,out.stdout.split())
    stats['Singular']+=1
    return d==0 or (d==1 and m<=c)


@lru_cache(None)
def different(n,s,t,cc):
    expected=2*len(s)-1 if cc else len(s)
    assert point(n,s,cc)[0]==expected
    if point(n,s,cc)[4] and signature(n,s,cc).isdisjoint(signature(n,t,cc)):
        return True
    if degree_test(n,s,t,cc,0) or degree_test(n,t,s,cc,0):
        return True
    if n%2==0 and all((i+n//2)%n in a for a in (s,t) for i in a):
        return different(n//2,canon(n//2,{i%(n//2) for i in s}),
                         canon(n//2,{i%(n//2) for i in t}),cc)
    return False


def obstruction(n,s,cc):
    for q in range(2,n):
        if n%q:
            continue
        h=n//q
        blocks=[{i//q for i in s if i%q==j} for j in range(q)]
        full={j for j,b in enumerate(blocks) if len(b)==h}
        partial={j for j,b in enumerate(blocks) if 0<len(b)<h}
        if not full:
            continue
        if not partial:
            if cc or h>=3:
                return True
            if len(full)>=3 and len([d for d in sig(q,full) if 2*d!=q])<=len(full):
                return True
        for a in range(q):
            if ({(a-j)%q for j in full}==full and any((a-j)%q!=j for j in full)
                and all((a-j)%q==j for j in partial) and (not cc or len(partial)<=1)):
                return True
        if len(partial)==1:
            b=blocks[next(iter(partial))]
            if any((2*(i-j))%h for i in b for j in b) and any(
                {(a-i)%h for i in b}==b for a in range(h)):
                return True
    return False


def square(n,s,cc):
    # Equal dimension. Effective projective group has codimension >=2
    # fixed loci except possibly a real permutation with one transposition.
    if cc or len(s)>=5:
        return True
    import sympy as sp
    loc=list(sig(n,s))
    k=len(s)
    def jac(x):
        a=dict(zip(s,x))
        return sp.Matrix([[a.get((j-d)%n,0)+a.get((j+d)%n,0) for j in s] for d in loc])
    rng=random.Random(779)
    for _ in range(12):
        u=[rng.randint(1,20) for _ in s[:-1]]
        u.append(-sum(u))
        B=jac(u).nullspace()
        v=sum((rng.randint(1,5)*b for b in B),sp.zeros(k,1))
        x,y=sp.Matrix(u)+v,sp.Matrix(u)-v
        if (jac(x).rank()==jac(y).rank()==k and sorted(map(abs,x))!=sorted(map(abs,y))):
            return True
    return False


def run(N):
    units=[u for u in range(1,N+1) if gcd(u,N)==1]
    with (HERE/'supports.csv').open() as f:
        table={tuple(map(int,r['S'].split())):r for r in csv.DictReader(f) if int(r['N'])==N}
    for k in range(N+1):
        if N>12 and k>(N//2 if N<=17 else (7 if N==18 else 4)):
            continue
        shapes={canon(N,s) for s in combinations(range(N),k) if not s or s[0]==0}
        groups=defaultdict(list)
        for t in shapes:
            groups[sig(N,t)].append(t)
        for s in sorted(shapes):
            affine={shape(N,s,u) for u in units}
            if s!=min(affine):
                continue
            row=table[s]
            lags=sig(N,s)
            assert int(row['dihedral_classes'])==len(affine) and int(row['D'])==len(lags)
            eligible=len(lags)>k
            if N>12 and not eligible:
                continue
            for cc in (False,True):
                if N>12 and k>4 and cc:
                    continue
                fld='complex' if cc else 'real'
                if k<=2:
                    yes=not (cc and k==2 and 2*max(lags)==N)
                elif not eligible:
                    under=len(lags)<k or (cc and 2*max(lags)==N)
                    assert under or square(N,s,cc),(N,s,cc)
                    yes=False
                elif obstruction(N,s,cc):
                    yes=False
                else:
                    c=sum({(e*i+b)%N for i in s}==set(s) for e in (-1,1) for b in range(N))
                    yes=degree_test(N,s,s,cc,c)
                    if not yes:
                        raise AssertionError(('undecided diagonal',N,s,cc))
                assert yes==(row[fld+'_known'] in YES),(N,s,cc,yes,row)
                stats['diagonal']+=1
                # Test support-only even for real ambiguous diagonals.
                if eligible and (yes or not cc):
                    assert point(N,s,cc)[0]==(2*k-1 if cc else k),(N,s,cc)
                    for t in groups[lags]:
                        if t!=s:
                            assert different(N,s,t,cc),(N,s,t,cc)
                            stats['separations']+=1
                assert yes==(row[fld+'_unknown'] in YES)
                stats['four-way cells']+=2
        different.cache_clear()
        point.cache_clear()
        signature.cache_clear()
    print(N,stats,flush=True)

if __name__=='__main__':
    run(int(sys.argv[1]))
