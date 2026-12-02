"""Generate or replay the independent conflict covers of the final 52-point lift."""
import argparse
from collections import Counter
from itertools import combinations, product
from itertools import groupby
import json
import lzma
from pathlib import Path
import subprocess
from zipfile import ZipFile
from instances52 import cases, HERE

WORK = HERE.parents[1] / '.scratch' / HERE.name
DEST = HERE / 'certificates'
CNF = WORK / 'final52.cnf'
PROOF = WORK / 'final52.drat'

def digest(path):
    with path.open('rb') as file:
        from hashlib import file_digest
        return file_digest(file, 'sha256').hexdigest()

def generate(binary, data):
    run = subprocess.run([binary, CNF], input=data, capture_output=True, text=True, check=True)
    return list(map(int, run.stdout.split()))

def solve(name, verdict, proof=False):
    args = [name, '-q', CNF] + ([PROOF] if proof else [])
    result = subprocess.run(args, capture_output=True)
    assert result.returncode == verdict, (name, result.stdout[-200:], result.stderr)
    return result.stdout.decode()

def verify_positive(model, rows, mask):
    # Decode the two anchored selectors in their original slope enumeration
    # order, then check the solver's actual points and spectrum independently.
    literals = {int(v) for l in model.splitlines() if l.startswith('v ')
                for v in l.split()[1:] if int(v)>0}
    def options(xs):
        def extend(hs):
            i=len(hs)
            if i == len(xs):
                yield hs
                return
            for k in range(13):
                if not (mask >> k & 1): continue
                h=k*(xs[i]-xs[0])%13
                slopes=[(h-z)*pow(xs[i]-x,-1,13)%13 for x,z in zip(xs,hs)]
                if all(mask >> m & 1 for m in slopes) and max(Counter(slopes).values())<4:
                    yield from extend(hs+[h])
        return list(extend([0]))
    anchors=[(t,xs,options(xs)) for t,xs in enumerate(rows[:2])]
    anchors.sort(key=lambda row:(len(row[2]),-len(row[1]),row[0]))
    offset=1
    support=[]
    for t,xs,shapes in anchors:
        h=next(v for j,v in enumerate(shapes,offset) if j in literals)
        support.extend((x,z,t) for x,z in zip(xs,h))
        offset+=len(shapes)
    support.append((rows[2][0],next(z for z in range(13) if offset+z in literals),2))
    def direction(a,b):
        v=[(x-y)%13 for x,y in zip(a,b)]
        w=pow(next(x for x in v if x),-1,13)
        return tuple(x*w%13 for x in v)
    directions={direction(a,b) for a,b in combinations(support,2)}
    normals=[(1,a,b) for a,b in product(range(13),repeat=2)]+[(0,1,a) for a in range(13)]+[(0,0,1)]
    assert max(sum(sum(x*y for x,y in zip(d,n))%13==0 for d in directions) for n in normals)<=9
    for a in support:
        assert max(Counter(direction(a,b) for b in support if a!=b).values())<=3
    for u in range(1,13):
        assert len({u*x%13 for x,h,t in support})==13

def positive(binary):
    # x traverses F_13 once, so the x-axis is an explicit spectrum.
    # Each of the two principal rows is anchored, and one site has a free height.
    from lift_control import planted_rows, candidates
    rows = planted_rows()
    for mask,data in candidates(rows):
        stats = generate(binary,data)
        if stats[3]:
            assert stats[2]==1
            for solver in ('kissat','cadical'):
                verify_positive(solve(solver,10),rows,mask)
            return stats
    raise ValueError('no canonical mask admitted the planted tile')

def main(binary, create):
    print('positive control', positive(binary), flush=True)
    for name, entries in groupby(cases(), key=lambda case: case[0]):
        entries = list(entries)
        archive = DEST / ('lift-'+name+'.zip')
        manifest = archive.with_suffix('.json')
        if create and manifest.exists() and archive.exists():
            continue
        records = []
        with ZipFile(archive, 'w' if create else 'r') as zipfile:
            for _, j, data in entries:
                stats = generate(binary, data)
                assert stats[3] == 0
                if create:
                    solve('kissat', 20, proof=True)
                    zipfile.writestr(str(j), lzma.compress(PROOF.read_bytes(), preset=1))
                else:
                    PROOF.write_bytes(lzma.decompress(zipfile.read(str(j))))
                solve('cadical', 20)
                checked = subprocess.run(['drat-trim', CNF, PROOF], capture_output=True, check=True)
                assert b's VERIFIED' in checked.stdout.splitlines()
                records.append(dict(mask=j, stats=stats, cnf=digest(CNF), proof=digest(PROOF),
                                    check='s VERIFIED', second='CaDiCaL UNSAT'))
        if create:
            manifest.write_text(json.dumps(records)+'\n')
        else:
            assert records == json.loads(manifest.read_text())
        print(name, 'checked', flush=True)

if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--create', action='store_true')
    opts=parser.parse_args()
    main(opts.binary.resolve(), opts.create)
