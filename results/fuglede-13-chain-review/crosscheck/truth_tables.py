"""Exhaust every point-bit assignment on 30 sampled, distinct small CNFs.
Replay.audit checks the geometric clause prefix. Here additionally establish
the exact existential truth table of the cardinality auxiliaries."""
import re
from itertools import product
from pathlib import Path
from pysat.solvers import Solver
import replay
def main():
    c=replay.module(replay.root/'fuglede-three-dim','certify')
    bins={}
    for line in (replay.W/'sample.tsv').read_text().splitlines():
        tag,hashval,_=line.split()
        if not tag.startswith('fuglede-'):continue
        folder,params,key=tag.split('/')
        k,n,h=map(int,re.findall(r'\d+',params))
        mask={i for i in range(14) if int(key)>>i&1}
        pts=[u for u in product(range(13),repeat=2) if u not in c.TRI and all(c.slope(u,v) in mask for v in c.TRI)]
        if n-3<=len(pts)<=18:
            bins.setdefault(hashval,(tag,pts,mask,n,h))
    choices=sorted(bins.items(),key=lambda item:(len(item[1][1]),item[0]))[:30]
    assert len(choices)==30
    tested=0
    counts=[]
    for digest,(tag,pts,mask,n,h) in choices:
        f=c.generate(mask,pts,n,h)
        f.to_file(replay.cnf)
        assert replay.digest(replay.cnf)==digest
        # Count all pre-totalizer clauses from pairs and h+1 point line violations.
        from math import comb
        from itertools import combinations
        g=sum(c.slope(u,v) not in mask for u,v in combinations(pts,2))
        for s in mask:
            t=lambda u:(u[0] if s==13 else u[1]-s*u[0])%13
            for b in range(13):
                g+=comb(sum(t(u)==b for u in pts),1+h-sum(t(u)==b for u in c.TRI))
        with Solver(bootstrap_with=f.clauses[g:]) as solve:
            for bits in range(1<<len(pts)):
                pins=[(i+1 if bits>>i&1 else -i-1) for i in range(len(pts))]
                assert solve.solve(assumptions=pins)==(bits.bit_count()>=n-3)
                tested+=1
        counts.append(len(pts))
    print(len(choices),min(counts),max(counts),tested)
if __name__=='__main__':main()
