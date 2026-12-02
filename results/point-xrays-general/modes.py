"""Exact Fourier-minor test for the exceptional rational-angle quadruples."""
from itertools import permutations,combinations
from sympy import Poly,cyclotomic_poly,symbols

def check():
    X=symbols('X')
    for h,sets in ((4,[(0,1,2,3)]),(6,combinations(range(6),4)),
                   (12,[(0,3,1,10),(0,9,4,1)])):
        phi=Poly(cyclotomic_poly(h,X),X)
        count=0
        for S in sets:
            for l in range(2,h,2):
                exponents=(0,1,l,l+1)
                det=0
                for p in permutations(range(4)):
                    sign=(-1)**sum(a>b for a,b in combinations(p,2))
                    det+=sign*X**(sum(s*exponents[j] for s,j in zip(S,p))%h)
                rem=Poly(det,X).rem(phi)
                assert not rem.is_zero,(h,S,l)
                count+=1
        print(h,count,'nonzero cyclotomic residues')
if __name__=='__main__':check()
