"""Independent exact moment identities and a singular conditional-moment control."""
from collections import Counter
from itertools import combinations
from math import comb
import sympy as S

def six():
    a,b,c,u,v=S.symbols("a b c u v")
    power=[6,0,a,u,b,v,c+5*u**2/3]
    # Characteristic series exp(-sum p_i t^i/i) gives the monic polynomial.
    e=[S.Integer(1)]
    for k in range(1,7):
        e.append(S.expand(-sum(power[j]*e[k-j] for j in range(1,k+1))/k))
    for k in range(7,13):
        power.append(S.expand(-sum(e[i]*power[k-i] for i in range(1,7))))
    def deck(k):
        return S.expand(sum((-1)**j*comb(k,j)*power[j]*power[k-j] for j in range(k+1)))
    assert deck(6)==30*a*b+12*c
    d8,d10,d12=(deck(k) for k in [8,10,12])
    # Eliminate v^2 and uv, in that order, leaving a quadratic in u^2.
    d12=S.expand(d12-d10*d12.coeff(v,2)/d10.coeff(v,2))
    d12=S.expand(d12-d8*d12.coeff(v)/d8.coeff(v))
    assert d8.coeff(v)==-528*u/5 and d10.coeff(v,2)==-S.Rational(1248,5)
    assert not d12.has(v) and S.Poly(d12,u).terms()[0]==((4,),2232)
    assert all(i%2==0 for (i,) in S.Poly(d12,u).monoms())

def additive_types():
    # Test the quantitative bound in the earlier manuscript, Lemma 2.5.
    def relations(points):
        d=[b-a for a,b in combinations(points,2)]
        return sum(x+y==z for x,y in combinations(d,2) for z in d)
    assert relations((0,1,10,100))==4
    fewest=min(relations((0,)+t) for t in combinations(range(1,7),3))
    assert fewest>4
    print("Fewest distinct-occurrence addition triples at four sites in span 6:",fewest)

def subset():
    for n,s,k in [(27,6,4),(32,10,6)]:
        terms=lambda i:[(-1)**(j-1)*j**(i-1) for j in range(1,s+1)]
        pivot=lambda i:sum(c*comb(n,s-j) for j,c in enumerate(terms(i),1))
        def mixed(i):
            return sum(a*b*comb(n,s-j-l) for j,a in enumerate(terms(i),1)
                       for l,b in enumerate(terms(k),1) if l+j<=s)
        assert [i for i in range(1,n+1) if not pivot(i)]==[k]
        assert all(mixed(i) for i in range(1,n+1))
        if n==32:assert -S.Rational(pivot(k+2),12*mixed(2))==S.Rational(3256,375)
    a=[1,1,4,6,7,8,8,9,10,12,15,15]
    b=[0,3,4,5,6,7,9,10,11,12,13,16]
    deck=lambda x,k:Counter(sum(t) for t in combinations(x,k))
    assert deck(a,4)==deck(b,4)
    # For m=2 the conditional histograms agree. At the first differing
    # conditional moment, verify the predicted difference row by row.
    for m in range(2,18):
        if Counter(x%m for x in a)!=Counter(x%m for x in b):continue
        for k in range(1,13):
            delta=[sum(x**k for x in a if x%m==r)-sum(x**k for x in b if x%m==r)
                   for r in range(m)]
            if any(delta):break
        else:raise AssertionError
        lower=[Counter(sum(t)%m for t in combinations(a,i)) for i in range(4)]
        for h in range(m):
            assert sum(z*(-1)**(j-1)*j**(k-1)*lower[4-j][(h-j*r)%m]
                       for r,z in enumerate(delta) for j in range(1,5))==0
    assert deck(a[:-1]+[14],4)!=deck(b,4)

if __name__=="__main__":
    six()
    additive_types()
    subset()
    print("Symbolic elimination, Moser pivots, mixed pivots and singular control passed.")
