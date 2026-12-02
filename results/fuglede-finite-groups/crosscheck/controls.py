"""Direct quotient-grid CNFs, small model counts, true and false spectral pairs,
power sums, literal projectivity coverage. Run with the repository tools Python."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path
import sys

import numpy as np
from pysat.card import CardEnc
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver

from geometry import D, S, plane_lines, projected
from profiles import models


def direct(p,h,mask):
    # Two ordered bits encode the heights 0,1,2 without duplicate models.
    F = CNF()
    ids = IDPool(start_from=2*p*p+1)
    for i in range(1,p*p+1):
        F.append([-i-p*p,i])
    for s in range(p+1):
        deficient = []
        for points in plane_lines(p,s):
            lits = points + [i+p*p for i in points]
            if mask >> s & 1:
                F.extend(CardEnc.equals(lits,2,vpool=ids).clauses)
            else:
                F.extend(CardEnc.atmost(lits,h,vpool=ids).clauses)
                witness=ids.id()
                deficient.append(witness)
                # Exact mask, since total mass from a good direction is 2p.
                for a,b in combinations(lits,2):
                    F.append([-witness,-a,-b])
        if deficient:
            F.append(deficient)
    return F


def direct_tests():
    for p in (11,13):
        for entry in (D/'certificates'/f'manifest-{p}.txt').read_text().splitlines():
            name=entry.split()[0]
            _,kind,h,b=name.split('-')
            if kind=='profile':
                direct(p,int(h),int(b)).to_file(str(S/('direct-'+name+'.cnf')))
    for h in (3,4):
        bits=35
        a=len(projected(direct(5,h,bits),50))
        b=models(5,h,bits,canonical=False)
        assert a==b
        print('direct / polynomial, p=5, H, #grids',h,a,flush=True)
    ys=[(0,0),(10,11),(1,8),(8,12),(6,9),(3,11),(7,9),
        (4,6),(2,10),(4,7),(1,5),(5,12),(2,3)]
    mass=Counter((x,y) for x,pair in enumerate(ys) for y in pair)
    bits=sum(1<<s for s in [0,1,2,3,5,6,9,13])
    pins=[(1 if mass[x,y]>=k else -1)*(1+13*x+y+169*(k-1))
          for x,y,k in product(range(13),range(13),(1,2))]
    for h in (5,6):
        with Solver(bootstrap_with=direct(13,h,bits)) as solver:
            assert solver.solve(assumptions=pins)==(h==6)


def spectral():
    sys.path.insert(0,str(D/'reference'))
    import finite_grid as ref
    p=13
    # Use a different nonsquare, translate both sets and move the origin.
    n=5
    assert all(i*i%p!=n for i in range(p))
    A=[(k*k,k,k,2) for k in range(p)]+[(n*k*k,n*k,k,3-n) for k in range(p)]
    B=[(0,2*k,0,k*k+8) for k in range(p)]+[(1,0,-2*n*k,n*k*k+8) for k in range(p)]
    decoy=(3,0,4,2)
    pool=B+[decoy]
    F=CardEnc.equals(range(1,len(pool)+1),26)
    for (i,u),(j,v) in combinations(enumerate(pool,1),2):
        residues=Counter(sum((a-b)*x for a,b,x in zip(u,v,point))%p for point in A)
        if set(residues.values())!={2}:
            F.append([-i,-j])
    with Solver(bootstrap_with=F) as solver:
        assert solver.solve() and not solver.solve(assumptions=[len(pool)])
    assert ref.is_spectrum(p,A,B) and ref.is_spectrum(p,B,A)
    assert not ref.is_spectrum(p,A,B[1:]+[decoy])
    # A curved graph in three-space has a coordinate spectrum, tiles by a plane.
    graph=[(x,x*x,x**3) for x in range(5)]
    assert ref.is_spectrum(5,graph,ref.find_spectrum(5,graph))
    shifts=ref.find_tiling_complement(5,graph)
    assert len({tuple((a+b)%5 for a,b in zip(g,t)) for g,t in product(graph,shifts)})==125


def powers():
    for p in (5,7,11,13):
        count=0
        # Test all polys through degree 4 for every integral mean.
        for e in range(1,5):
            vand=np.array([[pow(t,j,p) for t in range(p)] for j in range(e+1)])
            for start in range(p**e,p**(e+1),8192):
                nums=np.arange(start,min(start+8192,p**(e+1)))
                c=np.column_stack([nums//p**i%p for i in range(e+1)])
                g=c @ vand % p
                g=g[g.sum(1)%p==0]
                k=g.sum(1)//p
                M=np.maximum(k[:,None]-g,0).sum(1)
                assert np.all(M>=p-1-e) and np.all(2*M<=e*k*(k+1))
                count+=len(k)
        # For e>=5 all counterexamples to the lower bound require
        # 1<=M<=p-7. Exhaust EVERY multiset of such size, including repeats.
        for m in range(1,p-6):
            signatures={tuple(sum(pow(t,j,p) for t in a)%p for j in range(1,m+1))
                        for a in combinations_with_replacement(range(p),m)}
            assert len(signatures)==comb(p+m-1,m)
        # For all e, the maximal possible deficit under the root bound is at
        # most the sum of the capacities e*(k-r), r=0,...,k-1.
        for e,k in product(range(1,p),range(1,p)):
            assert 2*sum(e*(k-r) for r in range(k))==e*k*(k+1)
        ceil=(p+2)//4
        print('p, tested integral means, max K, max slice',p,count,p-1-ceil,p-ceil)


def coverage(p):
    # PGL acts sharply transitively on ordered triples. Make every matrix,
    # choosing its first nonzero entry in (a,c) to equal 1.
    transforms=[]
    for a,c in [(1,c) for c in range(p)]+[(0,1)]:
        for b,d in product(range(p),repeat=2):
            if (a*d-b*c)%p==0:
                continue
            image=[]
            for x,y in [(1,s) for s in range(p)]+[(0,1)]:
                u,v=(a*x+b*y)%p,(c*x+d*y)%p
                image.append(v*pow(u,-1,p)%p if u else p)
            transforms.append(image)
    assert len(transforms)==p*(p*p-1)
    orbits={}
    bysize=Counter()
    for mask in range(1<<(p+1)):
        if mask in orbits:
            continue
        s=[i for i in range(p+1) if mask>>i&1]
        for image in transforms:
            orbits[sum(1<<image[i] for i in s)]=mask
        bysize[len(s)]+=1
    bounds=defaultdict(list)
    chord=[]
    for entry in (D/'certificates'/f'manifest-{p}.txt').read_text().splitlines():
        _,kind,n,mask=entry.split()[0].split('-')
        if kind=='chord':
            chord.append(int(n)-1)
        else:
            bounds[orbits[int(mask)],kind].append(int(n))
    H=p-1
    for n in range(min(H,7),3,-1):
        for mask,rep in orbits.items():
            k=mask.bit_count()
            if k<=p-2 and k*(n//2)>=comb(n,2):
                assert any(m<=n for m in bounds[rep,'cap']) or any(h>=H for h in bounds[rep,'profile'])
        H=n-1
        if H<=4:
            break
    if H==3:
        assert H*(p+1)<4*p
        return
    for mask,rep in orbits.items():
        if 5<=mask.bit_count()<=p-2:
            assert any(h>=H for h in bounds[rep,'profile'])
    assert len(chord)==1 and (3*p+4)*chord[0]<comb(2*p,2)
    print('PGL orbit counts',p,[bysize[i] for i in range(5,p-1)])


if __name__=='__main__':
    for prime in (5,11,13):
        coverage(prime)
    spectral()
    powers()
    direct_tests()
