"""Exact witness, chart and reference checks; run from any directory."""
from itertools import combinations, product
from pathlib import Path
import csv
import sys

import sympy as sp

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'reference'))
import recovery  # comparison only


def vector(n, entries):
    return [entries.get(i,0) for i in range(n)]


def support(x):
    return {i for i,w in enumerate(x) if w}


def lags(n,s):
    return {min((i-j)%n,(j-i)%n) for i in s for j in s}


def correlations(x):
    n=len(x)
    pat=[0]*n
    for i,j in product(support(x),repeat=2):
        pat[(i-j)%n]+=x[i]*sp.conjugate(x[j])
    return tuple(map(sp.expand,pat))


def motions(n,s,t):
    return [(a,e) for a,e in product(range(n),(-1,1)) if {(a+e*j)%n for j in s}==set(t)]


def check(x,y,k,same):
    n=len(x)
    s,t=support(x),support(y)
    assert len(s)==len(t)==k
    assert (s==t)==same
    assert correlations(x)==correlations(y)
    corrupt=list(y)
    corrupt[next(iter(t))]+=12345
    assert correlations(x)!=correlations(corrupt)
    for a,e in motions(n,s,t):
        shifted=vector(n,{(a+e*j)%n:(x[j] if e==1 else sp.conjugate(x[j])) for j in s})
        i=min(t)
        assert any(sp.expand(shifted[j]*y[i]-shifted[i]*y[j])!=0 for j in t)
    if not same:
        assert not motions(n,s,t)


def witnesses():
    for n,s,w,v,a in [(8,(0,1,4,5),(2,4,8,12),(5,1,11,9),1),
                        (10,(0,1,2,5,7),(2,4,6,8,10),(5,4,3,11,7),2)]:
        x=vector(n,dict(zip(s,w)))
        y=vector(n,dict(zip(s,v)))
        assert recovery.coset_reflection(x,n//2,a)==y
        check(x,y,len(s),True)
    a,b,c,d=sp.symbols('a b c d',real=True)
    x=vector(8,dict(zip((0,1,4,5),(a,b,c,d))))
    y=recovery.coset_reflection(x,4,1)
    expected=((a+b-c+d)/2,(a+b+c-d)/2,(-a+b+c+d)/2,(a-b+c+d)/2)
    assert all(sp.expand(y[i]-v)==0 for i,v in zip((0,1,4,5),expected))
    assert correlations(x)==correlations(y)
    # Independent five-atom construction in pair sum/difference coordinates.
    for q in (5,12,33):
        a,c=14,20
        A,C=4,8
        pair=lambda a,b: ((a+b)//2,(a-b)//2)
        sites=(0,q,2,q+2,1)
        x=vector(2*q,dict(zip(sites,(*pair(a,A),*pair(c,C),17))))
        y=vector(2*q,dict(zip(sites,(*pair(c,A),*pair(a,C),17))))
        check(x,y,5,True)
        assert len(lags(2*q,sites))==6
    # Multiply H(z)+w by (b+d*z) or by its reversed conjugate.
    for h,q,imag in product((4,5,7),(3,9,19),(0,sp.I)):
        H=[j*j+2+imag*j for j in range(h)]
        b,d=2+imag,5+2*imag
        def build(b,d):
            entries={j*q:H[j]*b+H[j-1]*d for j in range(h)}
            entries.update({1:b,1+q:d})
            return vector(h*q,entries)
        x,y=build(b,d),build(sp.conjugate(d),sp.conjugate(b))
        check(x,y,h+2,True)
        assert len(lags(h*q,support(x)))>h+2
    for k in (5,6,7,9):
        h=2 if k==5 else k-2
        n=h*2**k
        ruler={2**j for j in range(k)}
        assert len(lags(n,ruler))==1+k*(k-1)//2
        assert all(recovery.classify_support(n,sorted(ruler),f) for f in ('real','complex'))
    # For the hole, use a symmetric Householder matrix, on each residue separately.
    L=sp.ones(3)*sp.Rational(2,3)-sp.eye(3)
    for q in (6,7,8,13):
        n=3*q
        x=vector(n,{r+j*q:w for r,b in zip((0,1,3),((0,9,12),(14,5,2),(3,3,3)))
                    for j,w in enumerate(b)})
        y=x.copy()
        for r in range(q):
            y[r::q]=list(L*sp.Matrix(x[r::q]))
        check(x,y,8,False)
        assert min(y[i] for i in support(y))>0
        assert (x,y)==recovery.vacancy_twins(q)
        if q==6:
            print('vacancy autocorrelation',correlations(x))
    # Actual real complex-generic failure on a fixed, holomorphically dense phase slice.
    n=38
    x,y=[0]*n,[0]*n
    x[0],x[1],x[19]=3,10,4*sp.I
    y[0],y[1],y[19]=6,5,8*sp.I
    check(x,y,3,True)
    assert recovery.classify_support(n,[19,1,0],'complex')
    assert recovery.classify_support(n,[19,1,0],'complex-holomorphic') is False
    # Known-support and unknown-support questions about the same data can differ.
    for q in (3,5,8):
        s={q*j for j in range(6)}|{1,1+q,1+3*q}
        for f in ('real','complex'):
            assert recovery.classify_support(6*q,list(s),f,True)
            assert recovery.classify_support(6*q,list(s),f,False) is False
    # Deliberately noncanonical in the input, including reflections and translations.
    for n,s in [(13,(7,12,9)),(22,(5,6,14,16))]:
        assert len(lags(n,s))>len(s)
        assert recovery.analyze(n,s,'complex')==(True,None)
    try:
        recovery.analyze(11,(0,3,0))
    except ValueError:
        pass
    else:
        raise AssertionError('duplicated site silently accepted')


def chart(n,s,t):
    k=len(s)
    common=sorted(set(s)&set(t))
    vals=dict(zip(common,(3,11,23)))
    ds=sorted(lags(n,s)|lags(n,t))
    # Build the actual 4k-column incidence differential with distinct
    # perturbations of the two signals, also at shared coordinates.
    cols=[]
    for side,sites in [(1,s),(-1,t)]:
        for j in sites:
            for step in (1,sp.I):
                col=[]
                for d in ds:
                    v=side*(step*vals.get((j-d)%n,0)+sp.conjugate(step)*vals.get((j+d)%n,0))
                    col.append(sp.re(v))
                    if 2*d%n:
                        col.append(sp.im(v))
                cols.append(sp.Matrix(col))
    D=sp.Matrix.hstack(*cols)
    assert D.rank()==D.rows
    A=sp.Matrix.hstack(*D.nullspace())
    for start in (0,2*k):
        U=sp.Matrix.vstack(*(A.row(i)+sp.I*A.row(i+1) for i in range(start,start+2*k,2)))
        assert U.rank()==k
    assert not any(all((a+e*j)%n==j for j in common) for a,e in motions(n,s,t))
    return bool(motions(n,s,t))


def literal():
    charts=[(8,(0,1,2,4),(0,1,2,6)),(8,(0,1,2,5),(0,1,4,7)),
            (8,(0,1,3,4),(3,4,6,7)),(9,(0,1,2,4),(1,3,4,5)),
            (9,(0,1,3,6),(0,1,4,7)),(9,(0,1,3,4),(0,2,4,6))]
    seen={(n,s):chart(n,s,t) for n,s,t in charts}
    for r in csv.DictReader((ROOT/'supports.csv').open()):
        n=int(r['N'])
        if n>9:
            break
        s=tuple(map(int,r['S'].split()))
        k=len(s)
        if k<=2:
            known=unknown=not (k==2 and 2*(s[1]-s[0])==n)
        elif len(lags(n,s))<=k:
            known=unknown=False  # real obstruction certified by census
        elif k==3:
            known=unknown=n%2==1 or n//2 not in lags(n,s)
        else:
            known=not seen[n,s]  # remaining case is the unaliased parallelogram
            unknown=False
        assert (known,unknown)==(r['hol_known']=='yes',r['hol_unknown']=='yes'),(r,known,unknown)
        assert '?' not in (r['hol_known'],r['hol_unknown'])


if __name__=='__main__':
    witnesses()
    literal()
    print('All independent examples, six tangent charts, and reference tests passed.')
