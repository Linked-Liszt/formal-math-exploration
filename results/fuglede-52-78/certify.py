"""Triangle-normalized slice CNFs. Rebuild with --create or replay by default."""
import argparse
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import json
import lzma
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
# Reuse the reviewed encoding without invoking its driver's paths or writing there.
sys.path.insert(0, str(ROOT/'results/fuglede-three-dim'))
from importlib.util import spec_from_file_location, module_from_spec
spec = spec_from_file_location("e3_slice_encoding", Path(sys.path[0])/"certify.py")
encoding = module_from_spec(spec)
spec.loader.exec_module(encoding)
from slices import TRI, cases, slope
from itertools import combinations

def solve(command, status):
    r = subprocess.run(command, capture_output=True)
    if r.returncode != status:
        raise RuntimeError((command, r.stdout[-1000:], r.stderr[-300:]))
    return r.stdout

def control(path):
    # Entire normalized parabola, a 13-site tile with the translated
    # contragredient image of the x-axis as spectrum. Pin no SAT variables.
    graph = {(7*(x*x-x)%13,(2*x-x*x)%13) for x in range(13)}
    assert set(TRI) <= graph
    dirs = {slope(x,y) for x,y in combinations(graph,2)}
    pts = [u for u in sorted(set(__import__('itertools').product(range(13), repeat=2))-set(TRI))
           if all(slope(u,v) in dirs for v in TRI)]
    formula = encoding.generate(dirs, pts, 13, 2)
    formula.to_file(path)
    for solver in ['kissat','cadical']:
        out = solve([solver,'-q',path], 10).decode()
        selected = {int(v) for line in out.splitlines() if line.startswith('v ')
                    for v in line.split()[1:] if int(v)>0}
        sites = set(TRI) | {x for i,x in enumerate(pts,1) if i in selected}
        # Missing direction, cap bound and n>=13 make this a spectral graph.
        assert len(sites)==13 and all(slope(x,y) in dirs for x,y in combinations(sites,2))
        missing = next(s for s in range(14) if s not in dirs)
        assert len({(x if missing==13 else y-missing*x)%13 for x,y in sites})==13

def main(create):
    directory=HERE/'certificates'
    directory.mkdir(exist_ok=True)
    scratch=ROOT/'.scratch'/HERE.name
    scratch.mkdir(parents=True,exist_ok=True)
    with TemporaryDirectory(dir=scratch) as work:
        cnf, proof = (Path(work)/s for s in ('slice.cnf','slice.drat'))
        control(cnf)
        # Each archive is an independent checkpoint.
        for k,n,h in [(4,6,6),(5,8,5),(9,11,5),(9,10,3),(10,12,3),(7,8,3),(7,9,4)]:
            name=f'slopes{k}-points{n}-line{h}'
            archive=directory/(name+'.zip')
            if create and archive.exists() and (directory/(name+".json")).exists():
                continue
            records=[]
            with ZipFile(archive,'w' if create else 'r') as z:
                for mask,pts in cases(k,n,h):
                    key=str(sum(1<<s for s in mask))
                    encoding.generate(mask,pts,n,h).to_file(cnf)
                    if create:
                        solve(['kissat','-q',cnf,proof],20)
                        z.writestr(key,lzma.compress(proof.read_bytes(),preset=1))
                    else:
                        proof.write_bytes(lzma.decompress(z.read(key)))
                    solve(['cadical','-q',cnf],20)
                    out=solve(['drat-trim',cnf,proof],0)
                    assert b's VERIFIED' in out.splitlines()
                    records.append([key,sha256(cnf.read_bytes()).hexdigest(),
                                    sha256(proof.read_bytes()).hexdigest(),'s VERIFIED','CaDiCaL UNSAT'])
            manifest=directory/(name+'.json')
            if create: manifest.write_text(json.dumps(records,indent=1)+'\n')
            else: assert records==json.loads(manifest.read_text())
            print(name,len(records),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--create',action='store_true')
    main(parser.parse_args().create)
