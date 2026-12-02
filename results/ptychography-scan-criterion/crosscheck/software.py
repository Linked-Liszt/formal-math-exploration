"""Referee tests through the public interface, with an exact labelled-bin oracle."""
from itertools import combinations
from pathlib import Path
import sys
import sympy as sp
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"reference"))
from scan import generic,uniform
from three_site import nowhere_zero,recover
from two_scan import spectra,BETA

I = sp.I


def identical(w,t,x,y):
    n = len(w)
    z = sp.Symbol("z")
    phi = sp.cyclotomic_poly(n,z)
    # Evaluate the Laurent intensity difference modulo the cyclotomic polynomial.
    for s in t:
        u,v = [[a[j]*sp.conjugate(w[(j-s)%n]) for j in range(n)] for a in (x,y)]
        for k in range(n):
            terms = [0]*n
            for j in range(n):
                for l in range(n):
                    terms[(k*(l-j))%n] += u[j]*sp.conjugate(u[l])-v[j]*sp.conjugate(v[l])
            poly = sum(sp.expand(c)*z**a for a,c in enumerate(terms))
            if sp.simplify(sp.rem(poly,phi,z))!=0:
                return False
    return True


def witness(w,t,verdict):
    assert verdict.status=="no" and verdict.pair is not None
    x,y = verdict.pair
    assert any(sp.simplify(a*sp.conjugate(b)-c*sp.conjugate(d))!=0
               for a,c in zip(x,y) for b,d in zip(x,y))
    assert identical(w,t,x,y)


def main():
    # Exact subgroup partners, with three residue classes, wrapped scan inputs,
    # a probe with a missing class, and both parities on the eight-site raster.
    for n,t in [(9,(-5,7)),(8,(1,3,5,7)),(8,(0,2,4,6)),(6,(-2,1))]:
        w = [(1+j+(2-j)*I)/sp.Integer(3) for j in range(n)]
        witness(w,t,uniform(n,w,t))
        w = [z if (j%2 if n==8 else j%3) else 0 for j,z in enumerate(w)]
        witness(w,t,uniform(n,w,t))
    assert not identical((1,I),(1,),[0,0],[1,0])
    for n,w,t in [(7,(0,0,0,1+I,2,3,I),(2,5)),(6,(1,2,0,0,0,0),(0,2,4)),
                  (7,(0,1,2,3,0,0,0),(0,2))]:
        result = generic(n,w,t)
        if n==7 and t==(2,5):
            assert result.status=="yes"
        else:
            witness(w,t,result)
    for w,t in [((1,1,3*I,0),(1,3)),((1,1+I,I,0),(0,2))]:
        witness(w,t,generic(4,w,t))
    w = tuple(sp.Integer(j+2)+I*(j*j+1) for j in range(8))
    assert uniform(8,w,(1,2,4)).status=="unknown"
    assert generic(8,w,(1,2,4)).status=="unknown"
    for n in [4,5]:
        p = ((1,1,I,1+I) if n==4 else (1,1+I,2-I,I,-1+2*I))
        assert uniform(n,list(map(sp.conjugate,p)),range(n-1)).status=="yes"
    for n in [2,3,4]:
        m=n//2
        w = [1]*m+[1+I]+[0]*(n-m-1)
        assert generic(n,w,(0,m)).status=="yes"
        witness(w,(0,),generic(n,w,(0,)))

    n = 6
    w = (1+2*I,3-I,2*I)
    obj = tuple(2-j+(1+j)*I for j in range(n))
    t = [0,1,2,3,5]
    def lag(s,d):
        u = [obj[(s+i)%n]*sp.conjugate(z) for i,z in enumerate(w)]
        return sp.expand(sum(a*sp.conjugate(b) for a,b in zip(u[d:],u)))
    out = recover(n,w,t,*[{s:lag(s,d) for s in t} for d in (1,2)])
    assert all(sp.simplify(a*sp.conjugate(out[0])-b*sp.conjugate(obj[0]))==0
               for a,b in zip(out,obj))
    t = (1,3,4,5)
    witness(w+(0,0,0),t,nowhere_zero(n,w,t))
    y = (0,2,0,0,3,0)
    a = tuple(j*j for j in y)
    b = tuple(sp.expand_complex(abs(v+BETA*y[k-1])**2) for k,v in enumerate(y))
    sol = spectra(a,b)
    assert len(sol)==2 and sol[0][1]*sol[1][4]!=sol[0][4]*sol[1][1]
    print("classifier, collisions, negative detector control, unknowns and inverses passed")


if __name__=="__main__":
    main()
