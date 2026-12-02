"""Adversarial projection and general incidence/range-sum tests. Exact."""
from itertools import product
from math import prod
from collections import Counter
import numpy as np
from controls import directions

def profile_tests(p):
    ns=directions(p,3)
    T=np.arange(p,dtype=int)
    # Inverse evaluation matrix: basis polynomial delta_a(t)=1-(t-a)^(p-1).
    from math import comb
    inverse=np.array([[(int(j==0)-comb(p-1,j)*pow(-a,p-1-j,p))%p for a in range(p)] for j in range(p)])
    assert np.all((np.array([[pow(t,j,p) for j in range(p)] for t in range(p)])@inverse)%p==np.eye(p))
    rng=np.random.default_rng(p)
    N=0
    for d in range(1,p):
        # All at 5,7. Larger fields exhaustive through degree three, seeded patches above.
        lo=product(range(p), repeat=d-1) if p<=7 or d<=3 else rng.integers(p,size=(5,d-1))
        for low in lo:
            powers=np.array([[pow(x,j,p) for x in range(p)] for j in range(d+1)])
            coeff=np.array([(a,*low,b) for a,b in product(range(p),range(1,p))])
            V=coeff@powers%p
            for g in V:
                k=int(sum(g))//p
                if sum(g)!=p*k or not 1<=k<p:continue
                deficit=int(np.maximum(k-g,0).sum())
                assert p-1-d<=deficit<=d*k*(k+1)//2
                N+=1
    print('range profiles',p,N,flush=True)
    # Missing-hypothesis witness.
    W=np.array([(t,0,t*t%p) for t in range(p)]+[(0,t,(1+t*t)%p) for t in range(p)])
    values=ns@W.T%p
    assert min(len(set(v)) for v in values)>2
    assert sum(len(set(np.bincount(v,minlength=p)))==1 for v in values[ns[:,2]==0])==p-1
    print('counterexample',p,min(len(set(v)) for v in values),max(np.bincount(v).max() for v in values))
    samples=[W,np.array([(t,t*t%p,t**3%p) for t in range(p)]),
             np.array([(a,b,a*b%p) for a,b in product(range(p),repeat=2)])]
    # Locally valid quotients of mass mp: unions of lifted full rows and triangle.
    for m in (2,3,4,6,8,9):
        if m<p:samples.append(np.array([(x,y,(x*x+y**3)%p) for x,y in product(range(p),range(m))]))
    samples.append(np.array([(x,y,(x*y)%p) for x,y in product(range(p),repeat=2) if x+y>=p]))
    for X in samples:
        m=len(X)//p
        points=ns@X.T%p
        profiles=np.array([np.bincount(v,minlength=p) for v in points])
        H=profiles.max()
        coeff=(inverse@profiles.T)%p
        for a in ns:
            ids=np.where(ns@a%p==0)[0]
            u=np.all(profiles[ids]==m,axis=1)
            L=len(u)-int(u.sum())
            if 0<L and u.any():
                assert not coeff[max(1,L-1):,ids].any()
            if L<=2 and H<=p and 1<m<p:
                assert any(set(row)<={0,p} for row in profiles[ids])
            # Moment/annihilator rank in a univariate plane histogram.
        for g,c in zip(profiles,coeff.T):
            for j in range(1,p-1):
                if (g @ (T**0))%p:break
                if sum(int(g[t])*pow(t,j,p) for t in range(p))%p:break
                assert not c[p-1-j:].any()
    print('all pencils and plane-polynomial checks passed',p,flush=True)
if __name__=='__main__':
    from math import isqrt
    primes=[q for q in range(2,2198) if all(q%d for d in range(2,isqrt(q)+1))]
    excluded=[]
    for n in range(1,2198):
        fail=False
        for q in primes:
            if q>n:break
            if n%q or q==13:continue
            a=n
            v=0
            while a%q==0:a//=q;v+=1
            self_conjugate=any(pow(q,t,13)==12 for t in range(1,13))
            assert self_conjugate==(q%13 not in (1,3,9))
            fail|=bool(n*v%2 and self_conjugate)
        if fail:excluded.append(n)
    assert set(excluded)&({1,2197}|set(range(13,170,13)))=={65,91,143}
    print('determinant exclusions among 1..2197',len(excluded),flush=True)
    for p in (5,7,11,13):profile_tests(p)
