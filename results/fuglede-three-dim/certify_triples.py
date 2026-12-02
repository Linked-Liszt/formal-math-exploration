"""Certify the normalized seven-point equal-chord classification."""
import argparse, json, lzma, subprocess
from itertools import combinations
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from certify import SCRATCH, LOGS, digest
from triples import C, GRID, P, T, chord, normalized_orbit


def generate():
    ids=IDPool()
    v={x:ids.id() for x in GRID}
    f=CNF()
    for x in T: f.append([v[x]])
    lengths={}
    lines={}
    for x,y in combinations(GRID,2):
        s,w=chord(x,y)
        token=lengths.setdefault((s,w),ids.id((s,w)))
        f.append([-v[x],-v[y],token])
        line=(s,x[0] if s==P else (x[1]-s*x[0])%P)
        lines.setdefault(line,set()).update([v[x],v[y]])
    for s in range(P+1):
        for a,b in combinations([a for (i,_),a in lengths.items() if i==s],2):
            f.append([-a,-b])
    for line in lines.values():
        for a,b,c in combinations(sorted(line),3):f.append([-a,-b,-c])
    f.extend(CardEnc.atleast(list(v.values()),7,vpool=ids,encoding=EncType.totalizer).clauses)
    return f,v

def run(regenerate=False):
    f,v=generate()
    SCRATCH.mkdir(parents=True,exist_ok=True)
    path=SCRATCH/'caps.cnf'
    proof=SCRATCH/'caps.drat'
    archive=LOGS/'seven-caps.drat.xz'
    record=LOGS/'seven-caps.json'
    # This cap is a subset of a tile of size 13. Complete along a missing slope.
    missing=next(s for s in range(P+1) if s not in {chord(x,y)[0] for x,y in combinations(C,2)})
    def intercept(x):
        return x[0] if missing==P else (x[1]-missing*x[0])%P
    graph={intercept(x):x for x in C}
    for x in GRID:graph.setdefault(intercept(x),x)
    assert len(graph)==13 and all(intercept(x)==t for t,x in graph.items())
    positive=f.copy()
    for x in GRID: positive.append([v[x] if x in C else -v[x]])
    positive.to_file(path)
    for solver in ('kissat','cadical'):
        if subprocess.run([solver,'-q',path],capture_output=True).returncode!=10:
            raise ValueError('positive cap failed')
    for support in sorted(normalized_orbit()):
        f.append([-v[x] for x in support])
    f.to_file(path)
    if regenerate:
        if subprocess.run(['kissat','-q',path,proof],capture_output=True).returncode!=20:
            raise ValueError('unexpected cap outside listed orbit')
    else:
        proof.write_bytes(lzma.decompress(archive.read_bytes()))
    verdict=subprocess.run(['drat-trim',path,proof],capture_output=True)
    if b's VERIFIED' not in verdict.stdout.splitlines(): raise ValueError('invalid DRAT')
    if subprocess.run(['cadical','-q',path],capture_output=True).returncode!=20:
        raise ValueError('second solver disagreed')
    row=[digest(path),digest(proof),'s VERIFIED','CaDiCaL UNSAT']
    if regenerate and not archive.exists():
        archive.write_bytes(lzma.compress(proof.read_bytes()))
        record.write_text(json.dumps(row)+'\n')
    if json.loads(record.read_text())!=row: raise ValueError('hash mismatch')
    print('Seven-cap orbit verified.')

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--regenerate',action='store_true')
    run(ap.parse_args().regenerate)
