"""Feed each fixed-grid fiber back into the symbolic solver as a one-ray problem."""
from collections import Counter, defaultdict
from itertools import combinations
import subprocess
import sys

def check(geometry, size, n):
    rows=defaultdict(set)
    circle=geometry=="circle"
    for subset in combinations(range(1,size), n-1 if circle else n-2):
        sites=(0,)+subset+(() if circle else (size,))
        gaps=tuple(b-a for a,b in zip(sites,sites[1:]+((size,) if circle else ())))
        if circle:
            gaps=min(word[i:]+word[:i] for word in (gaps,gaps[::-1]) for i in range(n))
        else:
            gaps=min(gaps,gaps[::-1])
        dist=[b-a for a,b in combinations(sites,2)]
        if circle:dist=[min(t,size-t) for t in dist]
        rows[tuple(sorted(dist))].add(gaps)
    h=Counter()
    for fiber in rows.values():
        g=min(fiber)
        answer=subprocess.check_output([sys.argv[1],geometry,str(n),"-1","5",",".join(map(str,g))],text=True)
        total=int(answer.split("maximum ")[1])
        assert total==len(fiber),(g,answer,fiber)
        h[total]+=1
    print(geometry,size,n,"checked profile by profile",dict(sorted(h.items())))
for args in [('line',11,6),('line',11,9),('circle',12,6),('circle',16,6)]:
    check(*args)
