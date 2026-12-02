"""Independent small-scale exclusion. Enumerate bottom widths directly, then pairwise CRT."""
from fractions import Fraction as Q
from itertools import combinations
from math import ceil, gcd, lcm

def admits(g,t):
    for top in range(1,ceil(g)):
        limit=2*g*(3*g-top)/(3*g+top)
        j=ceil(limit)-1
        upper=g*top*(6*g+j)/(2*g*(3*g-top)-j*(3*g+top))
        for bottom in range(top+1,int(upper)+1):
            x=Q(top*bottom,bottom-top)
            if x>=g: continue
            V=Q(bottom+top,bottom-top)
            # Three levels and their central negatives; each has two horizontal ends.
            offsets=[(x,1),((x-3*g)/2,(1+x/g)/2),((-x-3*g)/2,(x/g-1)/2)]
            pairs=[(t*(V+sign*y)+end*u,V+sign*y)
                   for u,y in offsets for sign in (1,-1) for end in (1,-1)]
            if any((2*u/(V+s*y)).denominator!=1 for u,y in offsets for s in (1,-1)):
                continue
            den=lcm(*(q.denominator for p in pairs for q in p))
            mods=[(int(a*den),int(b*den)) for a,b in pairs]
            if all((a-c)%gcd(b,d)==0 for (a,b),(c,d) in combinations(mods,2)):
                return True
    return False

if __name__=='__main__':
    for size,first in ((4,21),(5,15)):
        valid=[]
        for k in range(1,first+1):
            g,t=(Q(k,2),Q(3*k,2)) if size==4 else (Q(k),0)
            if admits(g,t):valid.append(k)
        assert valid==[first],(size,valid)
        print(size,'sources: first positive scale',first)
