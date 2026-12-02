"""Real support-only check for the failing diagonals not settled by the four-column table."""
import csv
from pathlib import Path
from generate import real, bound, support_lists, pending, orbit


def check(prime):
    real.P=prime
    real.normals.cache_clear()
    groups={}
    checked=0
    targets=0
    with Path(__file__).with_name('supports.csv').open() as f:
        for r in csv.DictReader(f):
            n,k=int(r['N']),int(r['k'])
            if n<=12 or (n,k)>=(18,8) or int(r['D'])<=k or r['real_unknown']=='rank':
                continue
            s=tuple(map(int,r['S'].split()))
            if (n,k) not in groups:
                groups[n,k]=support_lists(n,k)
            sig=tuple(map(bool,real.bins(n,s)))
            rivals=tuple(t for t in groups[n,k] if tuple(map(bool,real.bins(n,t)))==sig)
            real.normals(n,s)  # asserts full rank
            for t in pending(n,s,rivals,'real'):
                if t!=s:
                    if bound(n,s,t,'real',0) or bound(n,t,s,'real',0):
                        continue
                    # The even Fourier channel measures the q-site pair sums.
                    q=n//2
                    assert n%2==0 and all((i+q)%n in v for v in (s,t) for i in v)
                    u,w=[min(orbit(q,sorted({i%q for i in v}),False)) for v in (s,t)]
                    assert u!=w and (bound(q,u,w,'real',0) or bound(q,w,u,'real',0)),(n,s,t)
            checked+=1
            targets+=len(rivals)-1
    print(prime,checked,'extra source classes;',targets,'relevant inequivalent targets')


if __name__=='__main__':
    for p in (65537,1000003):
        check(p)
