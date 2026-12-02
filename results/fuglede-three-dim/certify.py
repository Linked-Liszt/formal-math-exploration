"""Generate/check a DRAT for each normalized slope mask, with a second solver."""
from pathlib import Path
from itertools import combinations
from hashlib import sha256
import argparse, lzma, subprocess, json
from zipfile import ZipFile
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from slices import P, TRI, cases, slope

HERE = Path(__file__).resolve().parent
SCRATCH = HERE.parents[1] / '.scratch' / HERE.name
LOGS = HERE / 'certificates'

def generate(mask, pts, n, bound):
    ids = IDPool()
    f = CNF()
    vs = {pt: ids.id() for pt in pts}
    for u,v in combinations(pts,2):
        if slope(u,v) not in mask:
            f.append([-vs[u],-vs[v]])
    for s in sorted(mask):
        for t in range(P):
            def on(u):
                return (u[0] if s==P else u[1]-s*u[0]) % P == t
            room = bound - sum(map(on,TRI))
            for group in combinations([vs[u] for u in pts if on(u)],room+1):
                f.append([-v for v in group])
    if len(pts)<n-3:
        f.append([])
    else:
        f.extend(CardEnc.atleast(list(vs.values()), n-3, vpool=ids, encoding=EncType.totalizer).clauses)
    return f

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

CASES = [(5,8,5),(7,8,3),(8,10,3),(5,7,3),(4,6,6),(9,11,4)]


def run_case(k,n,h,regenerate):
    name=f'k{k}-n{n}-h{h}'
    path=SCRATCH/'current.cnf'
    proof=SCRATCH/'current.drat'
    records=[]
    with ZipFile(LOGS/(name+'.zip')) as archive:
        for mask,pts in cases(k,n,h):
            bits=sum(1<<s for s in mask)
            generate(mask,pts,n,h).to_file(path)
            if regenerate:
                proc=subprocess.run(['kissat','-q',path,proof],capture_output=True)
                if proc.returncode!=20:
                    raise ValueError((name,bits,proc.returncode))
            else:
                proof.write_bytes(lzma.decompress(archive.read(f'{bits}.xz')))
            checker=subprocess.run(['drat-trim',path,proof],capture_output=True)
            if b's VERIFIED' not in checker.stdout.splitlines():
                raise ValueError((name,bits,checker.stdout[-500:]))
            second=subprocess.run(['cadical','-q',path],capture_output=True)
            if second.returncode!=20:
                raise ValueError(second.stdout[-500:])
            records.append([bits,digest(path),digest(proof),'s VERIFIED','CaDiCaL UNSAT'])
        if len(archive.namelist())!=len(records):
            raise ValueError('unexpected archive length')
    if json.loads((LOGS/(name+'.json')).read_text())!=records:
        raise ValueError('manifest mismatch')
    print(name,len(records),'verified',flush=True)


def spectral_control():
    # Take five points of the tiled graph (x,x²,0) with spectrum (u,0,0).
    # The linear normalization sends its points at x=1,2 to (0,1),(1,0).
    graph=[(x,(x*x)%P,0) for x in range(P)]
    assert all(len({(u*x)%P for x,_,_ in graph})==P for u in range(1,P))
    normalized={(7*(y-x)%P,(2*x-y)%P) for x,y,_ in graph[:5]}
    assert set(TRI)<=normalized
    directions={slope(u,v) for u,v in combinations(normalized,2)}
    for mask,pts in cases(8,5,3):
        if directions<=mask:
            f=generate(mask,pts,5,3)
            for i,v in enumerate(pts,1):
                f.append([i if v in normalized else -i])
            path=SCRATCH/'positive.cnf'
            f.to_file(path)
            for solver in ('kissat','cadical'):
                if subprocess.run([solver,'-q',path],capture_output=True).returncode!=10:
                    raise ValueError('known spectral control rejected')
            print('Known spectral pair slice accepted by both solvers.')
            return
    raise ValueError('positive mask not found')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--regenerate',action='store_true')
    args=ap.parse_args()
    SCRATCH.mkdir(parents=True,exist_ok=True)
    spectral_control()
    for params in CASES:
        run_case(*params,args.regenerate)
