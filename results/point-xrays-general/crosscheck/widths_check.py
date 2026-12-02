"""Divisor enumeration of the possible bottom width for each top width."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm
from sympy import divisors


def exists(t,mid):
    # t=2g. At the adjacent height the width is
    # t*((3t-2m)*n-3tm)/((3t+2m)*n+tm). Eliminate n between
    # numerator and denominator to obtain the positive divisor bound.
    for m in range(1,(t+1)//2):
        for v in divisors(4*t*t*m*(3*t+m)):
            n,rem=divmod(v-t*m,3*t+2*m)
            if rem or n<=m: continue
            L=F(n*m,n-m)
            V=F(n+m,n-m)
            g=F(t,2)
            if L>=g: continue
            pts=[]
            u,y=L,F(1)
            for i in range(6):
                for s in (-1,1):
                    height=V+y
                    pts.append((mid*height+s*u,height))
                u,y=(u-3*g*y)/2,(u/g+y)/2
            den=lcm(*(q.denominator for p in pts for q in p))
            mods=[(int(den*u),int(den*y)) for u,y in pts]
            if all((u-w)%gcd(a,b)==0 for (u,a),(w,b) in combinations(mods,2)):
                return m,n


if __name__=='__main__':
    for k in (4,5):
        last=21 if k==4 else 15
        hits=[]
        for spacing in range(1,last+1):
            result=exists(spacing,F(3*spacing,2)) if k==4 else exists(2*spacing,0)
            if result: hits.append((spacing,result))
        assert len(hits)==1 and hits[0][0]==last
        print(k,hits)
