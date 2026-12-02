from collections import Counter
from itertools import product, combinations
from exact import rref

directions = [(1,0),(0,1),(1,1),(1,-1),(2,1),(1,-2)]
tested = 0
for m,n in product(range(1,6),repeat=2):
    sites = list(product(range(m),range(n)))
    for d in range(1,len(directions)+1):
        for D in combinations(directions,d):
            M,N = sum(a for a,b in D),sum(abs(b) for a,b in D)
            if M>=m or N>=n:
                continue
            incidence = []
            atom = {(0,0):1}
            for a,b in D:
                bins = [a*y-b*x for x,y in sites]
                incidence.extend([[int(v==t) for v in bins] for t in sorted(set(bins))])
                new = Counter()
                for (x,y),v in atom.items():
                    new[x+a,y+max(b,0)] += v
                    new[x,y+max(-b,0)] -= v
                atom = new
            shifts = [[atom.get((x-i,y-j),0) for x,y in sites]
                      for i,j in product(range(m-M),range(n-N))]
            assert all(sum(v*w for v,w in zip(row,col))==0 for row in incidence for col in shifts)
            assert len(rref(shifts)[1]) == len(shifts) == m*n-len(rref(incidence)[1])
            tested += 1
print("Theorem 1 PASS:",tested,"valid grid/direction systems inside 1..5 by 1..5.")
