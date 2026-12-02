"""Audit every orbit in the delivered table. Optional argument: saved prime CSV directory."""
from collections import Counter
import csv
from itertools import groupby
from math import gcd
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]


def run():
    statuses=Counter()
    total=Counter()
    with (ROOT/'supports.csv').open() as f:
        for n,group in groupby(csv.DictReader(f),lambda r:int(r['N'])):
            rows=list(group)
            if len(sys.argv)>1:
                directory=Path(sys.argv[1])
                for p in (65537,1000003):
                    with (directory/f'{n}-{p}.csv').open() as src:
                        other={r['S']:r for r in csv.DictReader(src)}
                    assert len(other)==len(rows)
                    for r in rows:
                        old=other.pop(r['S'])
                        assert all(r[key]==v for key,v in old.items())
            full=(1<<n)-1
            units=[u for u in range(1,n+1) if gcd(u,n)==1]
            def encode(s):
                return sum(1<<(n-1-i) for i in s)
            def rotations(b):
                return {((b<<i)|(b>>(n-i))) & full for i in range(n)}
            count=0
            seen=set()
            for r in rows:
                s=tuple(map(int,r['S'].split()))
                assert len(set(s))==len(s)==int(r['k'])
                b=encode(s)
                dd=rotations(b)|rotations(encode((-i%n for i in s)))
                orbit=set()
                for u in units:
                    orbit.update(rotations(encode(u*i%n for i in s)))
                assert b==max(orbit) and b not in seen
                seen.add(b)
                assert len(orbit)==len(dd)*int(r['dihedral_classes'])
                ds={min((i-j)%n,(j-i)%n) for i in s for j in s}
                assert len(ds)==int(r['D'])
                count+=len(orbit)
                for k in ('real_known','real_unknown','complex_known','complex_unknown'):
                    statuses[r[k]]+=1
                    if n in {2,3,5,7,11,13,17,19,23} and len(ds)>len(s):
                        assert r[k] in {'rank','prior-yes'}
                if n==23 and len(ds)>len(s):
                    total['eligible at 23']+=1
            assert count==1<<n
            total.update({'subsets':count,'affine':len(rows),'dihedral':sum(int(r['dihedral_classes']) for r in rows)})
            print(n,len(rows),count,flush=True)
    assert '?' not in statuses
    print(total,statuses)

if __name__=='__main__':
    run()
