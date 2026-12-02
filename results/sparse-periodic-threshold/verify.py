"""Independent characteristic-zero checks. Full --examples replay took 4.9 s here."""
from itertools import combinations
from pathlib import Path
from math import gcd
from collections import Counter
import csv
import sys


def diffraction_examples():
    """Direct exact DFT intensities in Z[z]/Phi_N(z), standard library only."""
    examples=[
        (8,[1,0,0,0,1],(0,1,4,5),(2,4,8,12),(0,1,4,5),(5,1,11,9)),
        (10,[1,-1,1,-1,1],(0,1,2,5,7),(2,4,6,8,10),(0,1,2,5,7),(5,4,3,11,7)),
        (15,[1,-1,0,1,-1,1,0,-1,1],(0,1,2,5,7,10,12),(3,2,6,9,15,18,21),
         (0,1,2,5,7,10,12),(7,2,2,13,11,22,17)),
        (18,[1,0,0,-1,0,0,1],(1,3,6,7,9,12,13,15),(14,3,9,5,3,12,2,3),
         (0,3,6,7,9,12,13,15),(14,3,5,9,3,2,12,3))]
    for n,phi,s,x,t,y in examples:
        def reduce_poly(p):
            p=p.copy()
            for j in range(len(p)-1,len(phi)-2,-1):
                value=p[j]
                for i,c in enumerate(phi):
                    p[j-len(phi)+1+i]-=value*c
            return p[:len(phi)-1]
        def powers(sites,weights):
            data=[]
            for freq in range(n):
                factors=[]
                for sign in (1,-1):
                    amplitude=[0]*n
                    for j,w in zip(sites,weights):
                        amplitude[(sign*freq*j)%n]+=w
                    factors.append(reduce_poly(amplitude))
                p=[0]*(2*len(phi)-3)
                for i,a in enumerate(factors[0]):
                    for j,b in enumerate(factors[1]):
                        p[i+j]+=a*b
                data.append(reduce_poly(p))
            return data
        measured=powers(s,x)
        assert measured==powers(t,y)
        assert measured!=powers(t,(y[0]+1,*y[1:]))
    print('Exact DFT intensity checks passed for periods 8, 10, 15 and 18.')


def spectral_chart(complex_weights):
    import sympy as sp
    # One phase is fixed by taking the first coefficient positive real.
    z = (1 + sp.I*sp.sqrt(3))/2
    a,b,c,e,f=sp.symbols('a b c e f', real=True)
    params=[a,b,c,e,f] if complex_weights else [a,b,c]
    entries=[a,b+sp.I*e,c+sp.I*f] if complex_weights else [a,b,c]
    values=[]
    for j in range(6 if complex_weights else 4):
        t=sum(w*z**(j*i) for i,w in zip((0,1,3),entries))
        values.append(sp.expand_complex(t*t.conjugate()).expand())
    jac=sp.Matrix(values).jacobian(params).subs(dict(zip(params,[2,7,11,3,5])))
    return [sp.simplify(jac.extract(rows,range(len(params))).det())
            for rows in combinations(range(jac.rows),len(params))]


def cross(q):
    n=6*q
    b=[1,4,0,2,0,0]
    h=[1,2,3,4,5,6]
    def signal(v):
        ans=[0]*n
        for i in range(6):
            ans[q*i]=sum(t*h[(i-j)%6] for j,t in enumerate(v))
            ans[q*i+1]=v[i]
        return ans
    x=signal(b)
    y=signal([b[(1-j)%6] for j in range(6)])
    def pat(v):
        return [sum(a*v[(i+d)%n] for i,a in enumerate(v)) for d in range(n)]
    assert pat(x)==pat(y)
    assert all(any(bool(x[(a+u*i)%n])!=bool(y[i]) for i in range(n))
               for a in range(n) for u in (1,-1))
    y[0]+=1
    assert pat(x)!=pat(y)


def burnside(n,affine):
    """Count sets fixed by each group element via its cycle lengths."""
    coeff=[0]*(n+1)
    units=[u for u in range(1,n+1) if gcd(u,n)==1] if affine else [1,-1]
    for u in units:
        for a in range(n):
            sites=set(range(n))
            poly=[1]
            while sites:
                j=next(iter(sites))
                length=0
                while j in sites:
                    sites.remove(j)
                    length+=1
                    j=(u*j+a)%n
                shifted=[0]*length+poly
                poly=poly+[0]*length
                poly=[b+c for b,c in zip(poly,shifted)]
            coeff=[b+c for b,c in zip(poly,coeff)]
    size=n*len(units)
    assert not any(v%size for v in coeff)
    return [v//size for v in coeff]


def check_orbits(rows):
    affine,dihedral=Counter(),Counter()
    for r in rows:
        n,k=int(r['N']),int(r['k'])
        affine[n,k]+=1
        dihedral[n,k]+=int(r['dihedral_classes'])
    for n in range(1,max(n for n,k in affine)+1):
        for tally,group in [(affine,True),(dihedral,False)]:
            assert [tally[n,k] for k in range(n+1)]==burnside(n,group)
    print('Burnside orbit counts agree for every period, sparsity and group.')


if __name__=='__main__':
    diffraction_examples()
    if '--witness-only' in sys.argv:
        sys.exit()
    for complex_weights in (False,True):
        minors=spectral_chart(complex_weights)
        print('complex' if complex_weights else 'real', minors)
        assert all(x.is_zero is False for x in minors)
    for q in (3,4,5,17):
        cross(q)
    table=Path(__file__).with_name('supports.csv')
    with table.open() as f:
        all_rows=list(csv.DictReader(f))
        check_orbits(all_rows)
        rows=[r for r in all_rows if r['N']=='18' and r['S'] in
              ('0 1 3 4 6 9 10 12 15','0 1 3 4 6 9 12 13 15')]
    assert len(rows)==2
    assert all(r[f+'_known']=='rank' and r[f+'_unknown']=='cross-filter'
               for f in ('real','complex') for r in rows)
    if '--examples' in sys.argv:
        from reference.recovery import example, inequivalent, corr
        checked=0
        for row in all_rows:
            n=int(row['N'])
            s=tuple(map(int,row['S'].split()))
            for field in ('real','complex'):
                code=row[field+'_unknown']
                if code not in ('mean-reflection','channel','odd-parity','filter','slice',
                                'cross-filter','prior-no'):
                    continue
                known=code!='cross-filter'
                x,y=example(n,s,field,known)
                assert len(x)==len(y)==n
                assert {i for i,a in enumerate(x) if a}==set(s)
                assert sum(bool(a) for a in y)==len(s)
                assert not known or {i for i,a in enumerate(y) if a}==set(s)
                assert inequivalent(x,y) and corr(x)==corr(y),(n,s,field)
                checked+=1
        print(checked,'table obstruction examples reconstructed.')
    print('Two table rows independently reproduced. Exact circular measurements passed.')
