"""Independent, exact checks: dense Patterson sums, intrinsic motions, and table totals."""
from itertools import product, combinations
from math import prod, comb
from fractions import Fraction as Q
from pathlib import Path
from collections import Counter
import csv

HERE=Path(__file__).resolve().parent

def check(ns,x,y,want_D,different_sites=False):
    pts=list(product(*(range(n) for n in ns)))
    add=lambda a,b,sign:tuple((i+sign*j)%n for i,j,n in zip(a,b,ns))
    def pair(w):
        return w if isinstance(w,tuple) else (w,0)
    def dense(w):
        return {j:pair(w.get(j,0)) for j in pts}
    X,Y=dense(x),dense(y)
    def power(v):
        out=[]
        for h in pts:
            re=im=0
            for j,(a,b) in v.items():
                c,d=v[add(j,h,1)]
                re+=a*c+b*d
                im+=b*c-a*d
            out.append((re,im))
        return out
    sig={min(add(i,j,-1),add(j,i,-1)) for i in x for j in x}
    assert len(sig)==want_D>len(x)>=len(y)
    assert power(X)==power(Y)
    norm=lambda z:z[0]**2+z[1]**2
    for t,sign in product(pts,[1,-1]):
        if different_sites:
            assert {add(t,j,sign) for j in x}!=set(y)
        else:
            # Magnitudes suffice for the explicit weight witnesses.
            assert any(norm(X[j])!=norm(Y[add(t,j,sign)]) for j in pts)

def witnesses():
    s=[(0,0),(0,1),(1,0)]
    check((2,2),dict(zip(s,[1,(0,2),(3,4)])),dict(zip(s,[3,(0,2),(1,4)])),4)
    s=[(0,0),(0,1),(1,1)]
    t=[(0,0),(0,1),(1,3)]
    check((2,4),dict(zip(s,[1,2,(0,3)])),dict(zip(t,[1,2,(0,-3)])),4,True)
    pts=list(product(range(2),range(4)))
    for a,b in [([7,7,3,5,10,0,0,0],[10,7,0,5,7,0,3,0]),
                ([16,9,8,3,20,0,0,0],[17,12,7,0,18,0,2,0])]:
        check((2,4),{j:v for j,v in zip(pts,a) if v},{j:v for j,v in zip(pts,b) if v},6,True)
    for p in (5,7):
        x={(1,0):2,(1,1):3}
        y={(1,0):3,(1,1):2}
        for j in range(p):
            x[0,j]=2*(j+1)+3*((j-1)%p+1)
            y[0,j]=3*(j+1)+2*((j-1)%p+1)
        check((p,p),x,y,(3*p+1)//2)
    x,y={},{}
    weights={0:5,1:2,3:1}
    for j,v in weights.items():
        x[1,j]=v
        y[1,-j%6]=v
    for i in range(6):
        x[0,i]=sum(v*((i-j)%6+1) for j,v in weights.items())
        y[0,i]=sum(v*((i+j)%6+1) for j,v in weights.items())
    check((3,6),x,y,10,True)
    for p in (7,11):
        x,y={},{}
        for row,delta in zip([0,1,3],[1,2,3]):
            for j in range(p):
                if j:
                    x[row,j]=2 if j==delta else 1
                if j!=delta:
                    y[row,j]=2 if j==0 else 1
        check((p,p),x,y,(7*p+1)//2,True)
    for ns,coords,D in [((18,),[[(a+6*i,) for i in range(3)] for a in [0,1,3]],10),
                        ((3,3,3),[[(a,b,i) for i in range(3)] for a,b in [(0,0),(0,1),(1,0)]],11)]:
        rows=[[0,9,12],[14,5,2],[3,3,3]]
        def make(profiles):
            return {j:v for c,w in zip(coords,profiles) for j,v in zip(c,w) if v}
        check(ns,make(rows),make([rows[1],rows[0],rows[2]]),D,True)

def rank(rows):
    a=[list(map(Q,row)) for row in rows]
    r=0
    for j in range(len(a[0])):
        i=next((i for i in range(r,len(a)) if a[i][j]),None)
        if i is None:
            continue
        a[r],a[i]=a[i],a[r]
        for i in range(r+1,len(a)):
            t=a[i][j]/a[r][j]
            a[i]=[v-t*w for v,w in zip(a[i],a[r])]
        r+=1
    return r

def cross_chart():
    # Differentiate ordered *physical* data at a common Gaussian-integer input.
    pts=list(product(range(2),range(4)))
    def jac(s,x):
        rows=[]
        for h in pts:
            for imag in (False,True):
                row=[]
                for j in s:
                    plus=pts.index(((pts[j][0]+h[0])%2,(pts[j][1]+h[1])%4))
                    minus=pts.index(((pts[j][0]-h[0])%2,(pts[j][1]-h[1])%4))
                    a,b=x.get(plus,(0,0));c,d=x.get(minus,(0,0))
                    row.extend([d-b,a-c] if imag else [a+c,b+d])
                rows.append(row)
        return rows
    S=(0,1,2,3,4)
    for T in [(0,1,3,4,6),(0,1,2,4,5),(0,1,2,4,6)]:
        z={j:(2*j+3,j*j+1) for j in set(S)&set(T)}
        if rank(jac(S,z))==rank(jac(T,z))==8:
            print('Common rank-eight chart on',S,T,'at',z)
            return
    raise AssertionError('No chart')

def row_charts():
    # Coordinates in the Eisenstein basis (1, omega). Twice the real inner
    # product has integral matrix [[2,-1],[-1,2]].
    def dot(x,y):
        a,b=x
        c,d=y
        return 2*a*c+2*b*d-a*d-b*c
    def f(w,k):
        m=[sum(w[3*i:3*i+3]) for i in range(3)]
        z=[(a-c,b-c) for a,b,c in [w[3*i:3*i+3] for i in range(3)]]
        edges=[dot(z[0],z[1]),dot(z[0],z[2])]
        if k==7:
            edges.append(dot(z[1],z[2]))
        return m+edges+[sum(dot(a,a) for a in z)]
    for s,t in [((0,1,2,3,4,8),(0,1,2,3,7,8)),
                ((0,1,2,3,4,5,8),(0,1,2,3,6,7,8)),
                ((0,1,2,3,4,6,7),(0,1,2,3,4,5,6)),
                ((0,1,2,3,4,6,8),(0,1,2,3,4,5,6))]:
        seed=[(2*i*i+3*i+1) if i in s and i in t else 0 for i in range(9)]
        if max(s)==8 and s in [(0,1,2,3,4,8),(0,1,2,3,4,5,8)]:
            seed=[1,3,7,5,0,0,0,0,11]
        for mask in [s,t]:
            cols=[]
            for j in mask:
                a,b=seed.copy(),seed.copy()
                a[j]+=1
                b[j]-=1
                cols.append([i-l for i,l in zip(f(a,len(s)),f(b,len(s)))])
            assert rank(cols)==len(s)
        print('Common real row chart rank',len(s),'on',s,t)
    pts=list(product(range(2),range(2),range(3)))
    for x,y,D in [([4,4,4,2,3,0,0,0,5],[4,4,4,5,0,0,0,2,3],7),
                  ([4,4,4,1,1,3,0,0,5],[4,4,4,5,0,0,3,1,1],8)]:
        X={j:a for j,a in zip(pts,x) if a}
        Y={j:a for j,a in zip(pts,y) if a}
        check((2,2,3),X,Y,D,True)

def tables():
    for f in ['small.csv','prime.csv']:
        totals=Counter()
        for r in csv.DictReader((HERE/f).open()):
            if f=='small.csv':
                ns=tuple(map(int,r['group'].split('x')))
                s=list(map(int,r['sites'].split(',')))
            else:
                ns=(int(r['p']),)*int(r['d'])
                s=list(map(int,r['sites'].split()))
            pts=list(product(*(range(n) for n in ns)))
            diffs={tuple((a-b)%n for a,b,n in zip(pts[i],pts[j],ns)) for i in s for j in s}
            D=(len(diffs)+sum(all(2*i%n==0 for i,n in zip(x,ns)) for x in diffs))//2
            assert D==int(r['D'])
            totals[ns,len(s)]+=int(r['orbit'])
        assert all(m==comb(prod(ns),k) for (ns,k),m in totals.items())
    # The CRT makes a product of coprime orders cyclic. Compare every eligible
    # k<=4 row of the old table through period 24 via its actual CRT embedding.
    with (HERE.parent/'sparse-periodic-threshold/supports.csv').open() as f:
        compared=0
        for row in csv.DictReader(f):
            n,k,D=(int(row[j]) for j in ('N','k','D'))
            if k>4 or D<=k:
                continue
            from math import gcd
            a=next((i for i in range(2,n) if n%i==0 and gcd(i,n//i)==1),None)
            if a is None:
                continue
            b=n//a
            sites=[(i%a,i%b) for i in map(int,row['S'].split())]
            delta={((x-u)%a,(y-v)%b) for x,y in sites for u,v in sites}
            assert D==len({min(j,((-j[0])%a,(-j[1])%b)) for j in delta})
            assert all(row[c] in ('rank','prior-yes','small') for c in
                       ['real_known','real_unknown','complex_known','complex_unknown'])
            compared+=1
    print(compared,'eligible cyclic table rows agree through four sites')

if __name__=='__main__':
    witnesses()
    cross_chart()
    row_charts()
    tables()
    print('Exact witnesses, physical rank chart, folded bins and orbit totals passed.')
