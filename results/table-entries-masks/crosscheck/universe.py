"""Count bicolored graph orbits with no isolated vertex via Burnside,
independently of nauty. Compare against the entire candidate universe."""
from collections import Counter
from itertools import combinations_with_replacement
from math import factorial,gcd,prod
from pathlib import Path
import sys

def count(n):
    # After inclusion-exclusion on the cycles required to be isolated,
    # aggregate by the surviving tuple of cycle lengths, separately on each side.
    coeff=Counter()
    for k in range(1,n+1):
        for cycles in combinations_with_replacement(range(1,n+1),k):
            if sum(cycles)!=n:continue
            ways=factorial(n)//(prod(cycles)*prod(map(factorial,Counter(cycles).values())))
            for kept in range(1<<k):
                lengths=tuple(c for i,c in enumerate(cycles) if kept>>i&1)
                coeff[lengths]+=(-1)**(k-len(lengths))*ways
    total=sum(x*y*(1<<sum(gcd(i,j) for i in a for j in b))
              for a,x in coeff.items() for b,y in coeff.items())
    divisor=factorial(n)**2
    assert total%divisor==0
    return total//divisor

if __name__=='__main__':
    rows=[tuple(map(int,s.split())) for s in Path(sys.argv[1]).read_text().splitlines()]
    for n in range(1,8):
        total=count(n)
        assert total==sum(t for m,t,y in rows if m==n)
        print(n,total,sum(y for m,t,y in rows if m==n))
