"""Compare both prime replays, append conservative holomorphic verdicts, write CSV."""
import argparse
import csv
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
from reference.literal import CHARTS, certify, motions, parallelogram, singleton_graph

YES={'small','prior-yes','rank'}


def labels(n,s):
    return [min(j-i,n-j+i) for i,j in combinations(s,2)]


def holomorphic(n,s,r,counts):
    k=len(s)
    def fails(key):
        return r[key] not in YES|{'?'}
    if k<=2:
        val='no' if fails('complex_known') else 'yes'
        return val,val
    lags=labels(n,s)
    if fails('complex_known') or fails('real_known') or (k==3 and n%2==0 and n//2 in lags):
        return 'no','no'
    known='yes' if singleton_graph(n,s,lags) or parallelogram(n,s,lags) else '?'
    if (n,s) in CHARTS:
        target=CHARTS[n,s][0]
        if not certify(n,s,target):
            raise ArithmeticError('Failed holomorphic chart certificate.')
        if list(motions(n,s,target)):
            return 'no','no'
        return known,'no'
    if fails('complex_unknown') or fails('real_unknown'):
        return known,'no'
    only_shape=counts[k,tuple(sorted(lags))]==1
    if known=='yes' and len(set(lags))==len(lags) and 2*max(lags)!=n and only_shape:
        return known,'yes'
    return known,'?'


def assemble(directory,end,output):
    with output.open('w') as dest:
        writer=None
        smaller={}
        for n in range(1,end+1):
            first=directory/f'{n}-65537.csv'
            other=directory/f'{n}-1000003.csv'
            def read(path):
                with path.open() as src:
                    out=sorted(csv.DictReader(src),key=lambda r:
                               (int(r['k']),tuple(map(int,r['S'].split()))))
                keys={(r['N'],r['S']) for r in out}
                if len(keys)!=len(out) or any(int(r['N'])!=n for r in out):
                    raise ValueError(f'Duplicate row or wrong period in {path}')
                return out
            rows=read(first)
            if rows!=read(other):
                raise ValueError(f'Prime replays differ at N={n}')
            if int(rows[-1]['k'])!=n:
                raise ValueError(f'Incomplete period {n}')
            if writer is None:
                writer=csv.DictWriter(dest,fieldnames=[*rows[0],'hol_known','hol_unknown'],
                                      lineterminator='\n')
                writer.writeheader()
            counts=Counter()
            units=[u for u in range(1,n+1) if gcd(n,u)==1]
            for r in rows:
                s=tuple(map(int,r['S'].split()))
                lags=labels(n,s)
                if len(s)<3 or len(set(lags))!=len(lags):
                    continue
                # Count dihedral shapes, not just distinct affine source rows.
                shapes=set()
                for u in units:
                    shapes.add(min(tuple(sorted((e*u*(i-a))%n for i in s))
                                   for a in s for e in (1,-1)))
                for t in shapes:
                    counts[len(t),tuple(sorted(labels(n,t)))]+=1
            for r in rows:
                s=tuple(map(int,r['S'].split()))
                known,unknown=holomorphic(n,s,r,counts)
                step=gcd(n,*s)
                if s and step>1:
                    # A canonical support contains zero. Reduction of units
                    # onto the unit group of a divisor is surjective.
                    sub=tuple(i//step for i in s)
                    old_known,old_unknown=smaller[n//step,sub]
                    if old_known!='?':
                        assert known in ('?',old_known)
                        known=old_known
                    if old_unknown=='no':
                        assert unknown!='yes'
                        unknown='no'
                r['hol_known'],r['hol_unknown']=known,unknown
                if 2*n<=end:
                    smaller[n,s]=(known,unknown)
                writer.writerow(r)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('directory',type=Path)
    ap.add_argument('end',type=int)
    ap.add_argument('output',type=Path)
    a=ap.parse_args()
    assemble(a.directory,a.end,a.output)
