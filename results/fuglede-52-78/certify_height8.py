"""Row-choice CNF with forbidden partial assignments for the height-eight branch."""
from pathlib import Path
from hashlib import sha256
from itertools import combinations
from functools import cache
from zipfile import ZipFile
import json
import lzma
import subprocess
import argparse
from pysat.formula import CNF, IDPool
from height8 import charts, select, HERE, feasible

SCRATCH=HERE.parents[1]/'.scratch'/HERE.name
DIRS=[(1,a,b) for a in range(13) for b in range(13)]+[(0,1,a) for a in range(13)]+[(0,0,1)]
NORMAL_MASKS=[sum(1<<i for i,d in enumerate(DIRS) if sum(x*y for x,y in zip(d,v))%13==0)
              for v in DIRS]
@cache
def bit(x,y,z):
    v=(x%13,y%13,z%13)
    inv=pow(next(i for i in v if i),-1,13)
    return 1<<DIRS.index(tuple(i*inv%13 for i in v))

def make(pools,K):
    ids=IDPool()
    cnf=CNF()
    candidates=[]
    for i,(s,xs,hs) in enumerate(pools):
        row=[]
        for h in hs:
            for offset in ((0,) if i<2 else range(13)):
                pts=tuple((x,(y+offset)%13,s) for x,y in zip(xs,h))
                internal=0
                for a,b in combinations(pts,2):
                    internal|=bit(a[0]-b[0],a[1]-b[1],0)
                row.append((ids.id(),pts,internal))
        if row:
            cnf.append([v for v,_,_ in row])
        else:
            impossible=ids.id()
            cnf.extend([[impossible],[-impossible]])
        candidates.append(row)
    def extend(i,sites,choices,mask):
        if i==len(candidates):
            return
        for v,pts,internal in candidates[i]:
            new=mask|internal
            for x,y,z in pts:
                for a,b,c in sites:
                    new|=bit(x-a,y-b,z-c)
            if any((new&line).bit_count()>K for line in NORMAL_MASKS):
                cnf.append([-v]+[-u for u in choices])
            else:
                extend(i+1,sites+pts,choices+[v],new)
    if K<14 and all(candidates):
        extend(0,(),[],0)
    return cnf

def main(create):
    cnf=SCRATCH/'height8.cnf'
    proof=SCRATCH/'height8.drat'
    cs=charts()
    masks=sorted({r for _,r in cs})
    # A full tile on two skew lines, returned with unpinned slope choices.
    # With R={0,1}, each normalized row must be a line (a triangle has
    # three slopes). Use the actual control line bound seven. The x-axis
    # is a spectrum whichever feasible heights the solver selects.
    pools=[]
    for t,xs in [(0,tuple(range(6))),(1,tuple(range(6,13)))]:
        configs=[tuple(r*(x-xs[0])%13 for x in xs) for r in (0,1)]
        pools.append((t,xs,configs))
    assert len({x for _,xs,_ in pools for x in xs})==13
    make(pools,8).to_file(cnf)
    for solver in ['kissat','cadical']:
        assert subprocess.run([solver,'-q',cnf],capture_output=True).returncode==10
    # A feasible two-row subinstance also tests the production pencil limit.
    positive=next(select(rows,r)[:2] for rows,_ in cs for r in masks
                  if all(v[2] for v in select(rows,r)[:2]) and
                  feasible(select(rows,r)[:2]))
    make(positive,8).to_file(cnf)
    for solver in ['kissat','cadical']:
        assert subprocess.run([solver,'-q',cnf],capture_output=True).returncode==10
    # One archive per chart for restartability.
    for i,(rows,_) in enumerate(cs):
        archive=HERE/'certificates'/f'height8-{i}.zip'
        manifest=archive.with_suffix('.json')
        if create and archive.exists() and manifest.exists():continue
        record=[]
        with ZipFile(archive,'w' if create else 'r') as z:
            for j,r in enumerate(masks):
                make(select(rows,r),8).to_file(cnf)
                if create:
                    assert subprocess.run(['kissat','-q',cnf,proof],capture_output=True).returncode==20
                    z.writestr(str(j),lzma.compress(proof.read_bytes(),preset=1))
                else:
                    proof.write_bytes(lzma.decompress(z.read(str(j))))
                assert subprocess.run(['cadical','-q',cnf],capture_output=True).returncode==20
                check=subprocess.run(['drat-trim',cnf,proof],capture_output=True,check=True)
                assert b's VERIFIED' in check.stdout.splitlines()
                record.append([j,list(r),sha256(cnf.read_bytes()).hexdigest(),sha256(proof.read_bytes()).hexdigest(),
                               's VERIFIED','CaDiCaL UNSAT'])
        if create:manifest.write_text(json.dumps(record)+'\n')
        elif record!=json.loads(manifest.read_text()):
            raise ValueError(f'height-eight manifest mismatch for chart {i}')
        print(i,'checked',flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--create',action='store_true')
    main(ap.parse_args().create)
