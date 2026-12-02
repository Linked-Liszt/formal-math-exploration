"""Exact checks. Use repository tools-env Python. --through 26 checks dense CT ranks."""
import argparse
from itertools import combinations, combinations_with_replacement, product
from math import comb
from random import Random

import sympy as s
from detector import detector_rank, designs, grid
from reference.branches import exceptional
from reference.shells import pairs


def signs():
    voxels=list(product(grid(2),repeat=3))
    pixels=list(product(grid(3),repeat=2))
    f=s.Matrix([-4,-1,2,0,2,0,-1,2])
    g=s.Matrix([0,-1,-2,0,-2,0,3,2])
    # Integer table is 3 D3(t/2), from 1 + 2 cos(pi t/3).
    table=[3,2,0,-1,0,2]
    candidate_views=[]
    for v,sgn in enumerate([1,-1,1]):
        def entry(x,y,z,u,w):
            if v==2:
                x,y=y,x
            a,b=(2,1) if v==1 else (0,0)
            return table[(2*(u-y)+a*x)%6]*table[(2*(w-z)+b*x)%6]
        P=s.Matrix([[entry(*pt,*pix) for pt in voxels] for pix in pixels])/9
        assert P*g==sgn*P*f and sum(P*f)==0
        supp=[(1,*pt) for pt,val in zip(pixels,P*f) if val]
        assert any(s.Matrix(tri).det() for tri in combinations(supp,3))
        candidate_views.append(tuple(P*g))
        print('sign',sgn,list(P*f))
    assert len(set(candidate_views))>1
    assert all((2*u+w)%6 for u,w in pixels if u or w)
    assert f[0] and not g[0]


def interior_signs():
    # 3 D3(t/4), t integer, as exact elements of Q(sqrt(3)).
    r=s.sqrt(3)
    table=[3,1+r,2,1,0,1-r,-1,1-r,0,1,2,1+r]
    voxels=list(product(grid(2),repeat=3))
    pixels=list(product(grid(3),repeat=2))
    B=s.Matrix([[table[(4*(u-y)+2*x)%12]*table[(4*(v-z)+x)%12]/s.Integer(9)
                 for x,y,z in voxels] for u,v in pixels])
    U=s.Matrix([((2,1)[y+1]*(1,r-1)[z+1] if x==-1 else
                -(1,2)[y+1]*(r-1,1)[z+1]) for x,y,z in voxels])
    H=s.Matrix([(-1)**(x+y+2)*int(z==-1) for x,y,z in voxels])
    assert all(s.expand(v)==0 for v in B*U)
    assert all((2*u+v)%12 for u,v in pixels if u or v)
    for axis in (0,1):
        P=s.Matrix([[int((pt[1-axis],pt[2])==q) for pt in voxels] for q in pixels])
        assert P*H==s.zeros(9,1)
        assert all((P*U)[i] != 0 for i in (0,1,3))
    supp=[(1,*p) for p,v in zip(pixels,B*H) if s.expand(v)!=0]
    assert any(s.Matrix(tri).det() for tri in combinations(supp,3))
    assert U.row_join(H).rank()==2


def twins():
    coords=list(product(grid(3),repeat=2))
    voxels=list(product(grid(3),repeat=3))
    P=s.Matrix([[int((pt[1-axis],pt[2])==q) for pt in voxels]
                for axis in (0,1) for q in coords])
    A=s.Matrix([2 if z==0 and u else int(u==0) for u,z in coords])
    B=A+s.Matrix([u if z==0 else 0 for u,z in coords])
    assert sum(A)==7 and sum(B)==7 and P.row_join(A.col_join(B)).rank()==P.rank()
    bad=exceptional(P,coords,A,B)
    assert bad==[((-1,(0,0)),(-1,(0,0)))]
    C=B.copy()
    C[0]+=1
    C[6]-=1  # antisymmetry in a noncentral fiber, still consistent
    assert exceptional(P,coords,A,C)==[]
    for phases in product([1,s.I,-1,-s.I],repeat=3):
        mask=dict.fromkeys(coords,1)
        mask.update(zip([(0,0),(-1,0),(0,-1)],phases))
        projections=[]
        for view in [A,B]:
            exitwave={q:mask[q]*v for q,v in zip(coords,view)}
            twin={q:s.conjugate(exitwave[-q[0],-q[1]]) for q in coords}
            def correlations(wave):
                return [sum(wave.get((u+i,z+j),0)*s.conjugate(v)
                            for (u,z),v in wave.items())
                        for i,j in product(range(-2,3),repeat=2)]
            assert correlations(exitwave)==correlations(twin)
            projections.append([twin[q]/mask[q] for q in coords])
        a, b = (dict(zip(coords, col)) for col in projections)
        volume=s.Matrix([(a[y,z]+b[x,z])/3-sum(a[u,z] for u in grid(3))/9
                         for x,y,z in voxels])
        assert P*volume==s.Matrix(projections[0]+projections[1])
        for z in grid(3):
            assert sum((projections[0][i]-projections[1][i]
                       for i,q in enumerate(coords) if q[1]==z),0)==0


def shells():
    # Method 1: exponent support (binary forms).
    a,b=[2,1,0,2],[0,3,4,2]
    assert len({a[0]+x for x in b}|{x+b[0] for x in a})==6
    assert len({x+y for x in a for y in b})==7
    # Method 2: Euclidean harmonic projection, rational integer-scaled cubics.
    for n,R,expected in [(3,4,(6,7)),(4,9,(12,16))]:
        rng=Random(2026)
        X=s.symbols('x:'+str(n))
        Q=sum(t*t for t in X)
        lin=[sum(rng.randrange(-7,8)*t for t in X) for _ in range(R)]
        quad=[sum(rng.randrange(-7,8)*x*y for j,x in enumerate(X) for y in X[j:])
              for _ in range(R)]
        def lap(poly):
            return sum(poly.diff(t,2) for t in X)
        harms=[(2*n*b-Q*lap(b)).expand() for b in quad]
        rows=[]
        mons=[s.prod(m) for m in combinations_with_replacement(X,3)]
        for a,b in product(lin,harms):
            ab=a*b
            H=s.Poly((2*n+4)*ab-Q*lap(ab),*X)
            rows.append([H.coeff_monomial(m) for m in mons])
        def rank(matrix):
            return s.polys.matrices.DomainMatrix.from_Matrix(s.Matrix(matrix)).rank()
        assert (rank(rows[:R]+rows[R::R]),rank(rows))==expected
        star=list(range(R))+list(range(R,R*R,R))
        order=star+[j for j in range(R*R) if j not in star]
        enlarged=s.Matrix([rows[j] for j in order]).T
        pivots=enlarged.to_DM().rref()[1]
        extra=[divmod(order[j],R) for j in pivots if j>=len(star)]
        assert len(extra)==expected[1]-expected[0]
        print('Cartesian shell repair',n,[(i+1,j+1) for i,j in extra])
    for n in range(3,8):
        for l in range(2,9):
            assert len(pairs(n,l))==comb(n+l-1,l)-comb(n+l-3,l-2)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--through',type=int,default=7)
    args=parser.parse_args()
    for n in range(2,args.through+1):
        d, slopes=designs(n)
        assert all(abs(a)<d and abs(b)<d for a,b in slopes)
        assert len(slopes)==max(2,(n*n+n+1+4*n-1)//(4*n))
        p=2*n-1
        assert any(len({(a*j+b*k)%(p*d) for a,b in slopes})<n
                   for j,k in product(grid(p),repeat=2) if j or k)
        prime,r=detector_rank(n,d,slopes)
        assert r==n**3,(n,prime,r)
        print('CT',n,len(slopes),prime,r,flush=True)
    assert detector_rank(3,2,[(-1,-1)]*2)[1]<27
    signs()
    interior_signs()
    twins()
    shells()
    print('All finite checks passed.')


if __name__=='__main__':
    main()
