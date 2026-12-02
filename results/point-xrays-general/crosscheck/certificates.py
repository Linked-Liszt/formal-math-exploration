"""Independent index formulas and direct, geometry-based finite-box census."""
from hashlib import sha256
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path
from collections import Counter
import json, os, subprocess, sys

from pysat.card import CardEnc, EncType
from geometry import R, det, scan, hull, pick

D=Path(os.environ['TMPDIR'])
assert D.name=='referee-point-xrays-general'
C=R/'certificates'


def replay(cnf,proof,expected):
    assert sha256(cnf.read_bytes()).hexdigest()==expected[cnf.name]
    import gzip
    archived = proof
    proof = cnf.parent / archived.name
    proof.write_bytes(gzip.decompress(archived.with_suffix(".drat.gz").read_bytes()))
    assert sha256(proof.read_bytes()).hexdigest()==expected[proof.name]
    proc=subprocess.run(['drat-trim',str(cnf),str(proof)],capture_output=True,text=True)
    assert 's VERIFIED' in proc.stdout.splitlines()
    assert proc.returncode==0 or (proc.returncode==1 and 'c trivial UNSAT' in proc.stdout.splitlines())


def index(n):
    # Recognize bad *unordered* quadruples by trying all their traversals.
    forbidden=[]
    for quad in combinations(range(n),4):
        for a,b,c,d in permutations(quad):
            if (a+c-2*b)%n or (b+d-2*c)%n:
                continue
            order=n//gcd(n,b-a)
            if order==11 or order>12:
                forbidden.append(quad)
                break
    count=CardEnc.atleast(list(range(1,n+1)),13,encoding=EncType.seqcounter)
    rows=[[1]]+[[-x-1 for x in q] for q in forbidden]+count.clauses
    out=D/str(n)/'offsets.cnf'
    out.parent.mkdir(exist_ok=True)
    out.write_text(f'p cnf {count.nv} {len(rows)}\n'+''.join(' '.join(map(str,row))+' 0\n' for row in rows))
    archived=C/'offsets'/str(n)
    replay(out,archived/'offsets.drat',json.loads((archived/'sha256.json').read_text()))
    masks=[sum(1<<i for i in q) for q in forbidden]
    survivors=0
    for support in combinations(range(n),13):
        bits=sum(1<<i for i in support)
        survivors+=all(bits&m!=m for m in masks)
    assert not survivors
    print(n,len(forbidden),'identical CNF, verified, no 13-subset')


def fixed():
    record=json.loads((C/'fixed/verdict.json').read_text())
    S=list(map(tuple,record['sources']))
    x,X,y,Y=record['box']
    grid=list(product(range(x,X+1),range(y,Y+1)))
    pts=[v for v in grid if all(det(p,q,v) for p,q in combinations(S,2))]
    seen=set()
    for k in range(1,len(pts)+1):
        for group in combinations(pts,k):
            h=hull(group)
            if len(h)>=3:
                size=pick(h)
            elif k>1:
                size=gcd(*(b-a for a,b in zip(group[0],group[-1])))+1
            else:
                size=1
            if size!=k: continue
            key=tuple(tuple(sorted(scan(group,p,False).items())) for p in S)
            assert key not in seen
            seen.add(key)
    # Use the archival generator only to recover the fixed proof's numbering.
    from solver import instance
    formula,*_=instance(S,record['box'],'avoid')
    out=D/'instance.cnf'
    formula.write(out)
    replay(out,C/'fixed/proof.drat',record['sha256'])
    print('fixed box',len(seen),'distinct nonempty convex sets, distinct signatures; verified')


if __name__=='__main__':
    for n in range(13,20): index(n)
    q=json.loads((C/'offsets/indices20.json').read_text())
    assert len(set(q))>=13 and all(0<=x<20 for x in q)
    assert not any(all((a+i*d)%20 in q for i in range(4))
                   for a in q for d in range(1,20) if gcd(d,20)==1)
    fixed()
