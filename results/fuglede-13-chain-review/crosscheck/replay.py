"""Stratified DRAT replay. Run stages in separate python -B processes."""
import hashlib
import importlib.util
import itertools as it
import json
import lzma
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tarfile
import zipfile
from collections import Counter
from pysat.solvers import Solver

root=Path(__file__).resolve().parents[2]
W=Path(os.environ['TMPDIR'])
rng=random.Random(0xF013)
cnf=W/'archive.cnf'
proof=W/'archive.drat'
def module(folder,script):
    sys.path.insert(0,str(folder))
    spec=importlib.util.spec_from_file_location('submitted_'+script,folder/(script+'.py'))
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod
def digest(file):
    with file.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
def check(tag,hashes):
    assert [digest(cnf),digest(proof)]==list(hashes),tag
    out=subprocess.run(['drat-trim',cnf,proof],capture_output=True)
    if out.returncode:
        assert out.returncode==1 and b'c trivial UNSAT' in out.stdout and any(
            line.strip()=='0' for line in cnf.read_text().splitlines())
    assert b's VERIFIED' in out.stdout.splitlines()
    with (W/'sample.tsv').open('a') as f:
        print(tag,*hashes,sep='\t',file=f)
def first():
    D=root/'fuglede-finite-groups'
    c=module(D,'certify')
    c.WORK=W
    subprocess.run(['c++','-O3',D/'sample_profiles.cpp','-o',W/'sample_profiles'],check=True)
    C=D/'certificates'
    entries=[r.split() for r in (C/'manifest-13.txt').read_text().splitlines()]
    selected={r[0]:r[1:3] for r in rng.sample(entries,10)}
    with tarfile.open(C/'proofs-13.tar.xz','r|xz') as bundle:
        for item in bundle:
            name=Path(item.name).stem
            if name not in selected: continue
            _,kind,n,bits=name.split('-')
            good=tuple(s for s in range(14) if int(bits)>>s&1)
            f=c.profiles(13,int(n),good)[0] if kind=='profile' else c.geometry(13,int(n),set(good) if good else None)
            f.to_file(cnf)
            proof.write_bytes(bundle.extractfile(item).read())
            check(name,selected[name])

def audit(formula,pts,mask,n,h):
    # Independent direction test using scalar multiples (no division).
    vec={((a if s!=13 else 0)%13,(s*a if s!=13 else a)%13)
         for s in mask for a in range(1,13)}
    tri={(0,0),(1,0),(0,1)}
    def ok(x,y):
        return ((x[0]-y[0])%13,(x[1]-y[1])%13) in vec
    grid=list(it.product(range(13),repeat=2))
    assert pts==[x for x in grid if x not in tri and all(ok(x,y) for y in tri)]
    literals={u:i for i,u in enumerate(pts,1)}
    forbidden=[(-literals[u],-literals[v]) for u,v in it.combinations(pts,2) if not ok(u,v)]
    for s in mask:
        step=(1,s) if s!=13 else (0,1)
        remain=set(grid)
        while remain:
            x,y=min(remain)
            line={((x+i*step[0])%13,(y+i*step[1])%13) for i in range(13)}
            remain-=line
            for group in it.combinations(sorted(line & literals.keys()),h+1-len(line&tri)):
                forbidden.append(tuple(-literals[u] for u in group))
    g=len(forbidden)
    assert Counter(map(tuple,formula.clauses[:g]))==Counter(forbidden)
    # Pin original point bits, allow auxiliaries freely; test cardinality in
    # isolation too, so always-UNSAT production instances cannot pass trivially.
    tail=formula.clauses[g:]
    with Solver(bootstrap_with=tail) as count, Solver(bootstrap_with=formula.clauses) as full:
        for size in {0,len(pts),min(len(pts),n-3),min(len(pts),n-4)}:
            for trial in range(3):
                chosen=set(rng.sample(pts,size))
                pins=[i if u in chosen else -i for u,i in literals.items()]
                assert count.solve(assumptions=pins)==(size>=n-3)
                X=tri|chosen
                geometric=all(ok(u,v) for u,v in it.combinations(X,2))
                for s in mask:
                    heights=Counter(x if s==13 else (y-s*x)%13 for x,y in X)
                    geometric &= max(heights.values())<=h
                assert full.solve(assumptions=pins)==(geometric and size>=n-3)

def triangles(which):
    D=root/which
    c=module(D,'certify')
    gen=getattr(c,'encoding',c).generate
    archives=list(sorted((D/'certificates').glob('k*.zip' if which.endswith('dim') else 'slopes*.zip')))
    work=[]
    for path in archives:
        k,n,h=map(int,re.findall(r'\d+',path.stem))
        manifest=json.loads(path.with_suffix('.json').read_text())
        entries={int(key):(ha,hb) for key,ha,hb,*_ in manifest}
        masks={sum(1<<s for s in (*more,0,12,13)) for more in it.combinations(range(1,12),k-3)}
        assert set(entries)==masks and len(entries)==len(manifest)
        work.extend((path,k,n,h,bits,hashes) for bits,hashes in entries.items())
    for path,k,n,h,bits,hashes in rng.sample(work,110):
        mask={j for j in range(14) if bits>>j&1}
        pts=[u for u in it.product(range(13),repeat=2) if u not in c.TRI and all(c.slope(u,v) in mask for v in c.TRI)]
        f=gen(mask,pts,n,h)
        audit(f,pts,mask,n,h)
        f.to_file(cnf)
        with zipfile.ZipFile(path) as z:
            name=str(bits)+('.xz' if which.endswith('dim') else '')
            proof.write_bytes(lzma.decompress(z.read(name)))
        check(which+'/'+path.stem+'/'+str(bits),hashes)
def terminal():
    D=root/'fuglede-52-78'
    c=module(D,'certify_final52')
    c.CNF=cnf
    binary=W/'clauses52'
    subprocess.run(['c++','-O3',D/'clauses52.cpp','-o',binary],check=True)
    for name,j,data in rng.sample(list(c.cases()),15):
        path=D/'certificates'/('lift-'+name+'.zip')
        row=json.loads(path.with_suffix('.json').read_text())[j]
        assert row['stats']==c.generate(binary,data)
        with zipfile.ZipFile(path) as z:
            proof.write_bytes(lzma.decompress(z.read(str(j))))
        check(name+'/'+str(j),[row['cnf'],row['proof']])
    c=module(D,'certify_join')
    c.SCRATCH=W
    c.main(False)
    for k,a,b,*_ in json.loads((D/'certificates/join.json').read_text()):
        with (W/'sample.tsv').open('a') as f: print('join/'+str(k),a,b,sep='\t',file=f)
if __name__=='__main__':
    stage=sys.argv[1]
    if stage=='first':first()
    elif stage=='terminal':terminal()
    else:triangles(stage)
