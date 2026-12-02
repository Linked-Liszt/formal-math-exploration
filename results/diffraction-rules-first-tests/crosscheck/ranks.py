"""Check 480 minor and nullspace certificates against independently built geometry.
Requires python-flint and numpy. One process, below 1 GiB. Run from any directory."""
import csv
import json
import re
import numpy as np
from functools import cache
from itertools import product
from math import ceil, sqrt
from pathlib import Path
from flint import arb, ctx, fmpq, fmpz_poly as Poly, nmod_mat

base = Path(__file__).resolve().parents[1]
ctx.prec = 160


class Directions:
    def __init__(self, m):
        self.m = m
        n = 4*m
        self.modulus = Poly.cyclotomic(n)
        self.powers = [Poly([0]*i+[1]) % self.modulus for i in range(n)]
        self.weights = [arb.cos_pi_fmpq(fmpq(i, 2*m)) for i in range(self.modulus.degree())]
        # Split prime for all orders 4m, 1 <= m <= 10.
        self.prime = 100801
        assert all(self.prime % d for d in range(2, 318))
        for z in range(2,self.prime):
            if int(self.modulus(z)) % self.prime == 0:
                self.z = z
                break
        self.T = self.cos2(1)

    def cos2(self,k):
        return self.powers[k%(4*self.m)] + self.powers[-k%(4*self.m)]

    @cache
    def signed(self,coeffs):
        val=sum(x*y for x,y in zip(coeffs,self.weights))
        if not coeffs: return 0
        assert val>0 or val<0
        return 1 if val>0 else -1

    def sign(self,p):
        return self.signed(tuple(p.coeffs()))

    def geom(self,N,j,b,quarter,x,y,line):
        c,s=self.cos2(2*j),self.cos2(self.m-2*j)
        centre=4*b+quarter
        if not c or not s:
            start=4*(x if c else y)-2*N
            if line:
                return Poly([4*int(start<=centre<start+4 or centre==start+4==2*N)])
            return Poly([max(0,min(start+4,centre+2)-max(start,centre-2))])
        # Project the square to an interval; convolution of two uniforms gives
        # a trapezoidal density. Work in four times the detector coordinate.
        low=(2*x-N)*c+(2*y-N)*s
        if self.sign(c)<0: low+=2*c
        if self.sign(s)<0: low+=2*s
        a,b=2*c*self.sign(c),2*s*self.sign(s)
        if self.sign(a-b)>0: a,b=b,a

        def density(t):
            if self.sign(t)<=0 or self.sign(t-a-b)>=0: return Poly([])
            if self.sign(t-a)<0: return t
            if self.sign(t-b)<0: return a
            return a+b-t

        def cumulative(t):
            if self.sign(t)<=0: return Poly([])
            if self.sign(t-a)<0: return t*t
            if self.sign(t-b)<0: return a*(2*t-a)
            if self.sign(t-a-b)<0: return 2*a*b-(a+b-t)**2
            return 2*a*b

        t=centre-low
        return (density(t) if line else cumulative(t+2)-cumulative(t-2)) % self.modulus

    def check(self,r):
        n,m,q,rank=map(int,(r['N'],r['views'],r['quarter_offset'],r['rank']))
        bound=ceil(n/sqrt(2))+1
        pixels=[(i,j) for i,j in product(range(n),repeat=2) if r['support']=='square'
                or (2*i+1-n)**2+(2*j+1-n)**2<=n*n]
        M=[[self.geom(n,j,b,q,x,y,r['projector']=='line') for x,y in pixels]
           for j in range(m) for b in range(-bound,bound+1)]
        rows,cols,V=map(json.loads,(r['minor_rows'],r['minor_cols'],r['kernel_basis']))
        assert len(rows)==len(cols)==rank and len(V)==len(pixels)-rank
        mod=lambda a:int(a(self.z)) % self.prime
        assert nmod_mat([[mod(M[i][j]) for j in cols] for i in rows],self.prime).rank()==rank
        vectors=[[Poly(p)(self.T)%self.modulus for p in v] for v in V]
        for v in vectors:
            assert len(v)==len(pixels)
            assert all(not (sum(x*y for x,y in zip(row,v)) % self.modulus) for row in M)
        if V: assert nmod_mat([[mod(x) for x in v] for v in vectors],self.prime).rank()==len(V)
        if rank==len(pixels):
            def real(p):
                return float(sum(x*y for x,y in zip(p.coeffs(),self.weights)))
            physical=[]
            for idx,row in enumerate(M):
                angle=idx//(2*bound+1)
                c,s=self.cos2(2*angle),self.cos2(m-2*angle)
                unit=4 if not c or not s else abs(real(c)*real(s))*(8 if r['projector']=='strip' else 1)
                physical.append([real(x)/unit for x in row])
            assert abs(np.linalg.cond(physical)/float(r['condition_2'])-1)<1e-6
        else:
            assert r['condition_2']=='inf'
        if n==4 and r['support']=='disc' and q==1 and r['projector']=='strip' and m in (3,4):
            name='stripThree' if m==3 else 'stripFour'
            source=(base/'Check.lean').read_text().split('def '+name+' :')[1].split('def ')[0]
            entries=[int(a)+int(b)*self.cos2(1 if m==3 else 2)
                     for a,b in re.findall(r'⟨(-?\d+), (-?\d+)⟩',source)]
            actual=[x for i in (rows if m==3 else range(len(M))) for x in M[i]]
            assert entries==actual
        return rank


if __name__=='__main__':
    fields={m:Directions(m) for m in range(1,11)}
    seen=set()
    for row in csv.DictReader((base/'tomography.csv').open()):
        key=tuple(row[k] for k in ('N','views','quarter_offset','projector','support'))
        assert key not in seen
        seen.add(key)
        fields[int(row['views'])].check(row)
    assert len(seen)==480
    print('480 certified ranks, matching Lean strip entries')
