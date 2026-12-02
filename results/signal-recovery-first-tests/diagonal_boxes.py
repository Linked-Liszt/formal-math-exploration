"""Rational contraction certificates for the nine-diagonal Schur equations."""
from fractions import Fraction
from itertools import combinations
from math import factorial, prod
import json
from pathlib import Path
from diagonal_system import Minors


def sub(a,b):
    return (a[0]-b[0],a[1]-b[1])


def mul(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])


def div_exact(a,b):
    n = b[0]**2+b[1]**2
    r,i = mul(a,(b[0],-b[1]))
    assert r%n == i%n == 0
    return (r//n,i//n)


def determinant(a):
    a = [r[:] for r in a]
    prev,sign = (1,0),1
    for k in range(len(a)-1):
        i = next(i for i in range(k,len(a)) if a[i][k] != (0,0))
        if i != k:
            a[i],a[k] = a[k],a[i]
            sign = -sign
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                a[i][j] = div_exact(sub(mul(a[i][j],a[k][k]),mul(a[i][k],a[k][j])),prev)
        prev = a[k][k]
    return mul((sign,0),a[-1][-1])


def upper(a):
    return abs(a[0])+abs(a[1])


def lower(a):
    return max(map(abs,a))


def jet(terms, center, scale, degree):
    """Value and first derivatives, all multiplied by scale**degree."""
    out = [[0,0] for _ in range(10)]
    for monomial, coeff in terms.items():
        for index in (*monomial,None):
            remaining = [j for j in monomial if j != index]
            term = (coeff*scale**(degree-len(remaining)),0)
            for j in remaining:
                term = mul(term,center[j])
            slot = 0 if index is None else index+1
            out[slot][0] += term[0]
            out[slot][1] += term[1]
    return [tuple(z) for z in out]


def derivative_bound(terms, order, size):
    return sum(abs(c)*prod(range(len(m)-order+1,len(m)+1))*size**(len(m)-order)
               for m,c in terms.items() if len(m)>=order)


def check_boxes(path):
    record=json.loads(Path(path).read_text())
    a=record['matrix']
    scale=2**record['precision']
    radius=Fraction(1,2**180)
    minors=Minors(a)
    rows,cols=tuple(range(6)),tuple(range(3,9))
    pivot=minors.polynomial(rows,cols)
    equations=[minors.polynomial(rows+(i,),cols+(j,)) for i in range(6,9) for j in range(3)]
    degree=max(map(len,(m for eq in equations for m in eq)))
    unit=scale**degree
    centers=[]
    nreal=0
    for c in record['centers']:
        size=2+max(upper(v)//scale for v in c)
        pv=jet(pivot,c,scale,degree)[0]
        assert Fraction(lower(pv),unit) > radius*derivative_bound(pivot,1,size)
        jets=[jet(eq,c,scale,degree) for eq in equations]
        jac=[row[1:] for row in jets]
        maxentry=max(upper(x) for row in jac for x in row)
        det=lower(determinant(jac))
        inverse_bound=Fraction(unit*factorial(9)*maxentry**8,det)
        hessian=max(derivative_bound(eq,2,size) for eq in equations)
        contraction=inverse_bound*hessian*radius
        error=inverse_bound*Fraction(max(upper(row[0]) for row in jets),unit)
        assert contraction < 1 and error + contraction*radius < radius
        centers.append(c)
        if any(z[1] for z in c):
            assert max(abs(z[1]) for z in c)>radius*scale
            centers.append([(r,-i) for r,i in c])
        else:
            nreal+=1
    assert len(centers)==42
    for c,d in combinations(centers,2):
        assert max(lower(sub(u,v)) for u,v in zip(c,d)) > 2*radius*scale
    print("Disjoint simple rank-six roots:",len(centers),"real:",nreal)
    return nreal


if __name__ == '__main__':
    import sys
    check_boxes(sys.argv[1])
