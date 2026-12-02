"""Group adaptation of the earlier independent referee's homogeneous fibre test.
No candidate table, classifier, or submitted implementation is imported.
Only directed difference lookups enter the polynomial forms.
"""
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import combinations, product
import os
import random
import subprocess

from flint import nmod_mat

P = 65537
stats = Counter()


def mat(rows):
    return nmod_mat(rows, P)


def kernel(m):
    basis, dim = m.nullspace()
    return [tuple(int(basis[i,j]) for i in range(m.ncols())) for j in range(dim)]


def normal_matrix(n,t,h,cc):
    return mat([[h[diff[i][j]] if cc else h[diff[i][j]]+h[diff[j][i]] for j in t] for i in t])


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
        h=diff[s[i]][s[j]]
        jac[h][i]+=b[j]
        jac[h][j+(k if cc else 0)]+=a[i]
        v[h]+=a[i]*b[j]
    m=mat(jac)
    rank=m.rank()
    normals=kernel(m.transpose())
    coeff=[rng.randrange(1,P) for _ in normals]
    h=tuple(sum(c*u[i] for c,u in zip(coeff,normals))%P for i in range(n))
    return rank, normals, v, h, normal_matrix(n,s,h,cc).rank()==k-1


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
                data[diff[t[a]][t[b]]]+=u[a]*w[b]+(U[j][a]*U[i][b] if not cc and i!=j else 0)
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



def run(ns):
    global diff
    pts=list(product(*(range(n) for n in ns)))
    n=len(pts)
    diff=[[pts.index(tuple((i-j)%m for i,j,m in zip(a,b,ns))) for b in pts] for a in pts]
    point.cache_clear()
    motions=[tuple(diff[t][j if inv else diff[0][j]] for j in range(n))
             for inv,t in product([True,False], range(n))]
    def canonical(s):
        return min(tuple(sorted(f[i] for i in s)) for f in motions)
    counts=Counter()
    affine3=set()
    for k in (3,4):
        buckets=defaultdict(set)
        for mask in combinations(range(n),k):
            sig=frozenset(diff[i][j] for i in mask for j in mask)
            h=sum(i!=0 and i==diff[0][i] for i in sig)
            if (len(sig)+1+h)//2<=k:
                continue
            counts['eligible']+=1
            buckets[sig].add(canonical(mask))
            if ns==(3,3):
                # Enumerate invertible linear maps through their two columns.
                orbit=[]
                for (a,b),(c,d) in product(pts, repeat=2):
                    if (a*d-b*c)%3:
                        orbit.append(canonical(tuple(pts.index(((a*x+c*y)%3,(b*x+d*y)%3))
                                                    for x,y in (pts[i] for i in mask))))
                affine3.add(min(orbit))
        for sig,shapes in buckets.items():
            h=sum(i!=0 and i==diff[0][i] for i in sig)
            for mask in shapes:
                perms=[(i//n,tuple(f[j] for j in mask)) for i,f in enumerate(motions)
                       if {f[j] for j in mask}==set(mask)]
                for cc in (False,True):
                    # Distinct projective orbit points on a generic input.
                    c=len(set(perms if cc else [q for _,q in perms]))
                    failing=cc and h>=2 and len(sig)<=2*k-1
                    rank=point(n,mask,cc)[0]
                    assert rank==min(2*k-1 if cc else k,len(sig))
                    if failing:
                        # Rank deficiency or equal dimensions after normalization:
                        # finite stabilizer quotient parity as in the review.
                        counts['complex exceptions']+=1
                    else:
                        assert degree_test(n,mask,mask,cc,c),(ns,mask,cc,c)
                        counts['diagonals']+=1
                    for t in shapes-{mask}:
                        assert degree_test(n,mask,t,cc,0) or degree_test(n,t,mask,cc,0),(ns,mask,t,cc)
                        counts['cross']+=1
                    if rank<(2*k-1 if cc else k):
                        # Klein triple uses every edge and its signature fixes
                        # the triangle even when extra lags are allowed.
                        assert k==3 and h==3 and len(shapes)==1
    print(ns,dict(counts), 'eligible affine classes on 3^2' if affine3 else '',len(affine3) if affine3 else '',flush=True)
    if affine3:
        assert len(affine3)==3

if __name__=='__main__':
    for group in [(2,2,2),(2,4),(3,3),(4,4),(2,2,3)]:
        run(group)
