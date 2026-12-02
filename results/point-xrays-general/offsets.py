"""Necessary reflection-index test for 13 sources. Its SAT models are only index sets."""
from itertools import combinations
from math import gcd
from pathlib import Path
from pysat.card import CardEnc, EncType
import argparse
import hashlib
import json
import subprocess

ALLOWED={4,5,6,7,8,9,10,12}

def clauses(n):
    sets=set()
    for d in range(1,n):
        h=n//gcd(n,d)
        if h<4 or h in ALLOWED:
            continue
        for k in range(n):
            sets.add(tuple(sorted(1+(k+i*d)%n for i in range(4))))
    count=CardEnc.atleast(lits=list(range(1,n+1)),bound=13,encoding=EncType.seqcounter)
    return count.nv, [[1]] + [[-i for i in p] for p in sorted(sets)] + count.clauses

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('directory',type=Path)
    ap.add_argument('--stop',type=int,default=36)
    args=ap.parse_args()
    args.directory.mkdir(parents=True,exist_ok=True)
    for n in range(13,args.stop+1):
        out=args.directory/str(n)
        out.mkdir(exist_ok=True)
        nv,data=clauses(n)
        cnf,proof=out/'offsets.cnf',out/'offsets.drat'
        with cnf.open('w') as f:
            print('p cnf',nv,len(data),file=f)
            for row in data: print(*row,0,file=f)
        run=subprocess.run(['kissat',str(cnf),str(proof)],text=True,capture_output=True)
        if run.returncode==10:
            vals=[int(i)-1 for l in run.stdout.splitlines() if l.startswith('v ') for i in l[2:].split() if 0<int(i)<=n]
            S=set(vals)
            assert len(S)>=13 and all(any((a+i*d)%n not in S for i in range(4))
                for a in S for d in range(1,n) if n//gcd(n,d)>=4 and n//gcd(n,d) not in ALLOWED)
            (out/'indices.json').write_text(json.dumps(sorted(S))+'\n')
            print(n,sorted(S),flush=True)
            break
        if run.returncode!=20: raise RuntimeError(run.stdout+run.stderr)
        check=subprocess.run(['drat-trim',str(cnf),str(proof)],text=True,capture_output=True)
        if 's VERIFIED' not in check.stdout.splitlines():raise RuntimeError(check.stdout+check.stderr)
        (out/'check.log').write_text(check.stdout)
        hashes={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (cnf,proof)}
        (out/'sha256.json').write_text(json.dumps(hashes,indent=2)+'\n')
        print(n,'verified',proof.stat().st_size,flush=True)

if __name__=='__main__':main()
