"""Check larger family rows and selected high-dimensional rank certificates."""
import csv
from math import gcd
from itertools import combinations, product

import census as alg
import sympy as sp


def main():
    table={(int(r['N']),tuple(map(int,r['S'].split()))):r for r in csv.DictReader((alg.HERE/'supports.csv').open())}
    checked=set()
    def rep(n,s):
        return min(alg.shape(n,s,u) for u in range(1,n+1) if gcd(u,n)==1)
    def obstruction(n,s):
        s=rep(n,s)
        for f in (False,True):
            fld='complex' if f else 'real'
            assert alg.obstruction(n,s,f)
            assert all(table[n,s][fld+c] not in alg.YES|{'?'} for c in ('_known','_unknown'))
        checked.add((n,s))
    for n in range(1,25):
        if n%2==0 and n>=10:
            q=n//2
            obstruction(n,(0,1,2,q,2+q))
        for h in range(4,n//3+1):
            if n%h==0:
                q=n//h
                obstruction(n,(*range(0,n,q),1,1+q))
        for h in range(2,n//5+1):
            if n%h==0:
                q=n//h
                obstruction(n,(*range(0,n,q),*range(2,n,q),1))
        if n%3==0 and n>=18:
            q=n//3
            full={r+j*q for j in range(3) for r in (0,1,3)}
            for hole in (0,1):
                obstruction(n,full-{hole})
        if n%6==0 and n>=18:
            q=n//6
            for b in ((0,1,3),(0,1,4)):
                s=rep(n,tuple(range(0,n,q))+tuple(1+j*q for j in b))
                for cc in (False,True):
                    c=sum({(a+e*j)%n for j in s}==set(s) for a,e in product(range(n),(-1,1)))
                    assert alg.degree_test(n,s,s,cc,c)
                    fld='complex' if cc else 'real'
                    assert table[n,s][fld+'_known'] in alg.YES
                    assert table[n,s][fld+'_unknown']=='cross-filter'
    print(len(checked),'affine family cases with same-support twins')

    # Recreate the exceptional real slice with rational, signed site-action tests.
    n=24
    s=(0,1,2,4,5,9,12,13,16,17,21)
    W=sp.Matrix([[int(i%12==a)-int(i%12==b) for a,b in ((0,4),(1,5),(1,9))] for i in s])
    cols=[]
    for i in s:
        for w in W.columnspace():
            d=dict(zip(s,w))
            cols.append(sp.Matrix([d.get((i-h)%n,0)+d.get((i+h)%n,0) for h in range(n)]))
    assert sp.Matrix.hstack(*cols).rank()==W.rank()==3
    for e,a,sign in product((-1,1),range(n),(-1,1)):
        image=tuple((a+e*i)%n for i in s)
        if set(image)==set(s):
            m=sign*sp.eye(len(s))[[s.index(j) for j in image],:]-sp.eye(len(s))
            assert m.is_zero_matrix or W.row_join(m).rank()>3
    assert alg.degree_test(n,s,s,True,1)
    assert table[n,s]['real_known']=='slice' and table[n,s]['complex_known']=='rank'

    # Full unknown-support test for one large prime-order source. Index all
    # its dihedral rivals by the characteristic polynomial shortcut.
    n=23
    s=(0,1,2,3,4,5,6,7,8,9,11)
    assert len(alg.sig(n,s))==12
    rivals={alg.canon(n,(0,)+v) for v in combinations(range(1,n),len(s)-1)}
    rivals=[t for t in rivals if alg.sig(n,t)==alg.sig(n,s) and t!=s]
    for cc in (False,True):
        assert alg.degree_test(n,s,s,cc,1)
        assert all(alg.different(n,s,t,cc) for t in rivals)
    print('period 23, eleven sites,',len(rivals),'rivals per field')

if __name__=='__main__':
    main()
