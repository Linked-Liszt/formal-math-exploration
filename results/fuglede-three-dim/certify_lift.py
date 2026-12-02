"""Independent point-height CNF for the three rows, with two SAT controls."""
import argparse,json,lzma,subprocess
from itertools import combinations
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from certify import SCRATCH,LOGS,digest
from lifts import local_data,P,PROJECTIVE

def generate(rows,R):
    f=CNF()
    ids=IDPool()
    inputs=[(x,t) for t,xs in rows for x in xs]
    val={(x,t,h):ids.id() for x,t in inputs for h in range(P)}
    active={d:ids.id() for d in PROJECTIVE}
    for x,t in inputs:
        opts=[val[x,t,h] for h in range(P)]
        f.append(opts)
        for a,b in combinations(opts,2):f.append([-a,-b])
    for t,xs in rows[:2]:f.append([val[xs[0],t,0]])
    for t,xs in rows:
        for slope in R:
            for b in range(P):
                line=[val[x,t,(b+slope*x)%P] for x in xs]
                for group in combinations(line,4):f.append([-v for v in group])
    for (x,t),(u,s) in combinations(inputs,2):
        dx,dt=(x-u)%P,(t-s)%P
        for h in range(P):
            for k in range(P):
                dy=(h-k)%P
                cond=[-val[x,t,h],-val[u,s,k]]
                if dt==0 and dy*pow(dx,-1,P)%P not in R:
                    f.append(cond)
                else:
                    inv=pow(dx or dy or dt,-1,P)
                    f.append(cond+[active[dx*inv%P,dy*inv%P,dt*inv%P]])
    for v in PROJECTIVE:
        pencil=[a for w,a in active.items() if sum(b*c for b,c in zip(v,w))%P==0]
        f.extend(CardEnc.atmost(pencil,8,vpool=ids,encoding=EncType.totalizer).clauses)
    return f

def run(regenerate):
    rows,R=local_data()
    SCRATCH.mkdir(exist_ok=True,parents=True)
    path=SCRATCH/'lift.cnf'
    proof=SCRATCH/'lift.drat'
    archive=LOGS/'lift.drat.xz'
    record=LOGS/'lift.json'
    # The first local control embeds in a 13-point x-transversal with all
    # heights zero (spectrum the x axis). The second retains both large rows.
    for subset in ([(11,[0,1]),(1,[2])],rows[:2]):
        generate(subset,R).to_file(path)
        if subprocess.run(['kissat','-q',path],capture_output=True).returncode!=10:
            raise ValueError('local SAT control rejected')
    generate(rows,R).to_file(path)
    if regenerate:
        if subprocess.run(['kissat','-q',path,proof],capture_output=True).returncode!=20:
            raise ValueError('height assignment found')
    else:proof.write_bytes(lzma.decompress(archive.read_bytes()))
    check=subprocess.run(['drat-trim',path,proof],capture_output=True)
    if b's VERIFIED' not in check.stdout.splitlines():raise ValueError(check.stdout[-500:])
    if subprocess.run(['cadical','-q',path],capture_output=True).returncode!=20:
        raise ValueError('second solver disagrees')
    row=[digest(path),digest(proof),'s VERIFIED','CaDiCaL UNSAT']
    if regenerate and not archive.exists():
        archive.write_bytes(lzma.compress(proof.read_bytes()))
        record.write_text(json.dumps(row)+'\n')
    if json.loads(record.read_text())!=row:raise ValueError('hash mismatch')
    print('Lift refutation verified.')

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--regenerate',action='store_true')
    run(ap.parse_args().regenerate)
