"""Independent finite planar lemma. Pick an undetermined direction as vertical.
Use abscissa orbits and affine shears, never a preselected allowed slope mask.
Conflict clauses express the first inadmissible partial graph.
"""
import gzip
import hashlib
import json
import os
import subprocess
from collections import Counter
from itertools import combinations
from pathlib import Path

scratch = Path(os.environ["TMPDIR"])
here = Path(__file__).parent
p = 13

def abscissas(n):
    todo = set(combinations(range(p), n))
    while todo:
        xs = min(todo)
        yield xs
        todo.difference_update(tuple(sorted((a*x+b)%p for x in xs))
                               for a in range(1,p) for b in range(p))

def instance(xs, k, h):
    n = len(xs)
    clauses = []
    def var(i,y):
        return 1 + p*i+y
    for i in range(n):
        clauses.append([var(i,y) for y in range(p)])
    # Every genuine graph can be sheared to have its first two values zero.
    clauses += [[var(0,0)], [var(1,0)]]
    inv = {(i,j):pow((x-z)%p,-1,p) for i,x in enumerate(xs)
           for j,z in enumerate(xs[:i])}
    def visit(ys, slopes, scaled):
        i = len(ys)
        assert i < n, (xs, ys)
        for y in range(p):
            key = [-var(j,t) for j,t in enumerate(ys+[y]) if j>=2]
            # A common vertical scaling puts the first nonzero ordinate at 1.
            if not scaled and y>1:
                clauses.append(key)
                continue
            counts = Counter((y-z)*inv[i,j]%p for j,z in enumerate(ys))
            union = slopes | counts.keys()
            if len(union)>k or max(counts.values())>=h:
                clauses.append(key)
            else:
                visit(ys+[y],union,scaled or y!=0)
    visit([0,0], {0},False)
    return f"p cnf {n*p} {len(clauses)}\n" + ''.join(
        ' '.join(map(str,c))+' 0\n' for c in clauses)

def main():
    report = []
    for k,h in [(5,5),(7,3)]:
        for i,xs in enumerate(abscissas(8)):
            cnf = scratch/'own.cnf'
            proof = scratch/'own.drat'
            cnf.write_text(instance(xs,k,h))
            assert subprocess.run(['kissat',cnf,proof],stdout=subprocess.DEVNULL).returncode==20
            checked = subprocess.run(['drat-trim',cnf,proof],capture_output=True)
            assert b's VERIFIED' in checked.stdout
            name=f'graph-{k}-{i:02}.drat.gz'
            (scratch/name).write_bytes(gzip.compress(proof.read_bytes(),mtime=0))
            report.append((k,h,xs,hashlib.sha256(cnf.read_bytes()).hexdigest(),name))
            (scratch/'own.json').write_text(json.dumps(report,indent=1))
    print('verified',len(report))
if __name__=='__main__':
    main()
