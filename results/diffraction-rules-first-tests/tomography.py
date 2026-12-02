"""Exact area and line benchmarks. Polynomials have ascending rational coefficients."""
from fractions import Fraction as Q
from functools import cache
from itertools import zip_longest
from math import cos,pi,ceil,sqrt,lcm
import csv,json

def trim(a):
    a=list(a)
    while a and not a[-1]: a.pop()
    return tuple(a)

def add(a,b): return trim(x+y for x,y in zip_longest(a,b,fillvalue=0))
def scale(a,t): return trim(x*t for x in a)
def sub(a,b): return add(a,scale(b,-1))
def mul(a,b):
    if not a or not b: return ()
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): out[i+j]+=x*y
    return trim(out)

def divide(a,b):
    q=[0]*max(0,len(a)-len(b)+1)
    while a and len(a)>=len(b):
        i=len(a)-len(b)
        v=a[-1] if b[-1]==1 else Q(a[-1],b[-1])
        q[i]=v
        a=sub(a,(0,)*i+scale(b,v))
    return trim(q),a

def evaluate(a,x):
    out=0
    for v in reversed(a): out=out*x+v
    return out

@cache
def cosine(k):
    # C_k(2cos(t))=2cos(kt)
    if k<0: return cosine(-k)
    if k==0: return (2,)
    if k==1: return (0,1)
    return sub((0,)+cosine(k-1),cosine(k-2))

@cache
def minimal(m):
    f=cosine(m)
    for d in range(3,m+1,2):
        if m%d==0:
            f,r=divide(f,minimal(m//d))
            assert not r
    return f

class Field:
    def __init__(self,m):
        self.f=minimal(m)
        self.t=2*cos(pi/(2*m))
        # Isolate the largest root. Derivatives positive at hi exclude any larger root.
        q=10**12
        n=round(self.t*q)
        self.lo,self.hi=Q(n-2,q),Q(n+2,q)
        assert evaluate(self.f,self.lo)<0<evaluate(self.f,self.hi)
        d=self.f
        while len(d)>1:
            d=trim(i*d[i] for i in range(1,len(d)))
            assert evaluate(d,self.hi)>0
    def reduce(self,a): return divide(a,self.f)[1]
    def times(self,a,b): return self.reduce(mul(a,b))
    @cache
    def sign(self,a):
        if not a: return 0
        lo=hi=0
        for v in reversed(a):
            ends=[x*y for x in (lo,hi) for y in (self.lo,self.hi)]
            lo,hi=min(ends)+v,max(ends)+v
        assert lo>0 or hi<0
        return 1 if lo>0 else -1
    def inverse(self,a):
        f,g=self.f,a
        u,v=(),(1,)
        while g:
            q,r=divide(f,g)
            f,g=g,r
            u,v=v,sub(u,mul(q,v))
        assert len(f)==1
        return scale(u,Q(1,f[0]))

def matrix(field,n,m,quarter,line):
    rows=[]
    physical=[]
    for j in range(m):
        c=field.reduce(cosine(2*j))       # twice the direction cosines
        s=field.reduce(cosine(m-2*j))
        axis=not c or not s
        for b in range(-ceil(n/sqrt(2))-1,ceil(n/sqrt(2))+2):
            h=4*b+quarter
            row=[]
            for i in range(n):
                for k in range(n):
                    x,y=2*i-n,2*k-n     # twice lower coordinates
                    if axis:
                        start=2*(x if c else y)
                        if line:
                            val=4*int(start<=h<start+4 or h==start+4==2*n)
                        else:
                            val=max(0,min(start+4,h+2)-max(start,h-2))
                        row.append(trim((val,)))
                        continue
                    def edge(t):
                        terms=()
                        for dx,dy in ((0,0),(1,0),(0,1),(1,1)):
                            z=sub((t,),add(scale(c,x+2*dx),scale(s,y+2*dy)))
                            if field.sign(z)>0:
                                v=z if line else field.times(z,z)
                                terms=add(terms,scale(v,(-1)**(dx+dy)))
                        return scale(terms,field.sign(c)*field.sign(s))
                    row.append(edge(h) if line else sub(edge(h+2),edge(h-2)))
            # Restore physical units for the numerical SVD.
            denom=4 if axis else abs(evaluate(c,field.t)*evaluate(s,field.t))*(1 if line else 8)
            rows.append(row)
            physical.append([float(evaluate(a,field.t))/denom for a in row])
    return rows,physical

def pivots(rows,p):
    basis={}
    for i,row in enumerate(rows):
        v=list(row)
        for j in sorted(basis):
            if v[j]:
                t=v[j]
                v=[(x-t*y)%p for x,y in zip(v,basis[j][1])]
        j=next((j for j,x in enumerate(v) if x),None)
        if j is not None:
            inv=pow(v[j],-1,p)
            basis[j]=(i,[x*inv%p for x in v])
    return [basis[j][0] for j in sorted(basis)],sorted(basis)

def kernel(F,rows,rs,cs):
    a=[list(rows[i]) for i in rs]
    for i,j in enumerate(cs):
        idx=next(k for k in range(i,len(a)) if a[k][j])
        a[i],a[idx]=a[idx],a[i]
        inv=F.inverse(a[i][j])
        a[i]=[F.times(v,inv) for v in a[i]]
        for k in range(len(a)):
            if k!=i and a[k][j]:
                t=a[k][j]
                a[k]=[sub(x,F.times(t,y)) for x,y in zip(a[k],a[i])]
    vectors=[]
    for j in range(len(rows[0])):
        if j in cs: continue
        v=[()]*len(rows[0])
        v[j]=(1,)
        for i,c in enumerate(cs): v[c]=scale(a[i][j],-1)
        den=lcm(*(Q(x).denominator for col in v for x in col))
        v=[tuple(int(x*den) for x in col) for col in v]
        for row in rows:
            value=()
            for x,y in zip(row,v): value=add(value,mul(x,y))
            assert not F.reduce(value)
        vectors.append(v)
    return vectors

@cache
def residue(m):
    # Choose a split prime and one primitive (4m)-th root.
    n=4*m
    for p in range(1+n,100000,n):
        if p<1000 or any(p%i==0 for i in range(2,int(sqrt(p))+1)): continue
        for z in range(2,p):
            if pow(z,n,p)==1 and all(pow(z,n//i,p)!=1 for i in range(2,n+1) if n%i==0):
                t=(z+pow(z,-1,p))%p
                assert evaluate(minimal(m),t)%p==0
                return p,t

def run(folder,conditioning=True):
    if conditioning: import numpy as np
    with (folder/'tomography.csv').open('w') as f:
        writer=csv.writer(f)
        writer.writerow(['N','views','quarter_offset','projector','support','pixels','rank','condition_2','minor_rows','minor_cols','kernel_basis'])
        for m in range(1,11):
            F=Field(m)
            p,t=residue(m)
            for n in (2,3,4):
                for quarter in range(4):
                    for line in (False,True):
                        rows,physical=matrix(F,n,m,quarter,line)
                        for disc in (False,True):
                            cols=[i for i in range(n*n) if not disc or (2*(i//n)+1-n)**2+(2*(i%n)+1-n)**2<=n*n]
                            a=[[row[i] for i in cols] for row in rows]
                            rs,cs=pivots([[evaluate(v,t)%p for v in row] for row in a],p)
                            vectors=kernel(F,a,rs,cs) if len(cs)<len(cols) else []
                            cond='inf' if vectors else ''
                            if not vectors and conditioning:
                                cond=format(np.linalg.cond(np.array(physical)[:,cols]),'.8g')
                            writer.writerow([n,m,quarter,'line' if line else 'strip','disc' if disc else 'square',len(cols),len(cs),cond,json.dumps(rs),json.dumps(cs),json.dumps(vectors)])
            f.flush()
            print('views',m,flush=True)
if __name__=='__main__':
    import sys
    from pathlib import Path
    run(Path(sys.argv[1]))
