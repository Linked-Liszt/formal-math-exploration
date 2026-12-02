"""Exact real Jacobian ranks for every scan set, including empty scans.
A single evaluation reaching a geometric upper bound proves the generic rank.
"""
from itertools import combinations
from random import Random
from flint import fmpz_mat
import sympy as sp


def rows_at(n,w,x,s):
    p = [sp.conjugate(w[(j-s)%n]) for j in range(n)]
    u = [a*b for a,b in zip(p,x)]
    rows = []
    # Original detector powers and all inverse-DFT coefficients are related
    # by an invertible real-linear change of coordinates on real spectra.
    for d in range(n//2+1):
        deriv = [sp.expand(a*p[j]*sp.conjugate(u[(j-d)%n]) +
                           sp.conjugate(a*p[j])*u[(j+d)%n])
                 for j in range(n) for a in (1,sp.I)]
        rows.append(list(map(int,map(sp.re,deriv))))
        if d and 2*d!=n:
            rows.append(list(map(int,map(sp.im,deriv))))
    return rows


def audit(n,h,even=False):
    rng = Random(845+n+h)
    x = [rng.randrange(2,100)+sp.I*rng.randrange(2,100) for _ in range(n)]
    w = [1]*(h-1)+[1+sp.I]+[0]*(n-h)
    rows = [rows_at(n,w,x,s) for s in range(n)]
    passed = 0
    for k in range(n+1):
        for t in combinations(range(n),k):
            if even and t!=(0,n//2):
                continue
            A = [r for s in t for r in rows[s]]
            rk = fmpz_mat(A).rank() if A else 0
            # Partition only illuminated sites. Each component can rotate.
            groups = []
            for s in t:
                patch = {(j+s)%n for j in range(h)}
                neighbors = [g for g in groups if patch & g]
                groups = [g for g in groups if g not in neighbors]+[patch.union(*neighbors)]
            bound = sum(2*len(g)-1 for g in groups)
            assert rk==bound,(n,h,t,rk,bound)
            gaps = [b-a for a,b in zip(t,t[1:]+(t[0]+n,))] if t else []
            rule = bool(gaps and max(gaps)<=h and gaps.count(h)<=1)
            if not even:
                assert (rk==2*n-1)==rule
            passed += rk==2*n-1
    print(n,h,"full",passed,"of",1 if even else 2**n)


if __name__=="__main__":
    for n in range(3,10):
        for h in range(2,(n+1)//2+1):
            audit(n,h)
    for n in (2,4,6,8,10):
        audit(n,n//2+1,True)
