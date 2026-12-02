"""Replay exact covers sequentially from the repository root; no third-party packages.
A completed line/circle chunk is reusable only for the same solver sources
and when it agrees byte for byte with the supplied transcript.
"""
import hashlib
from pathlib import Path
import subprocess
import sys

here=Path(__file__).resolve().parent
root=here.parents[1]
scratch=root/'.scratch'/here.name/'replay'
scratch.mkdir(parents=True,exist_ok=True)
cap=root/'lean/capped.sh'

def command(args):
    return subprocess.run([cap,'-m','6G',*map(str,args)],cwd=root,
                          check=True,stdout=subprocess.PIPE,text=True).stdout

def compile_solver(name,flags=()):
    exe=scratch/(name+''.join(flags).replace('=','_'))
    command(['g++','-O3','-std=c++17',*flags,here/(name+'.cpp'),'-o',exe])
    return exe

def chunks(name,n,parts,reference):
    exe=compile_solver(name)
    data=(here/reference).read_text().splitlines(keepends=True)
    width=len(data)//parts
    assert len(data)==width*parts
    fingerprint=hashlib.sha256((here/(name+'.cpp')).read_bytes()+
                               (here/'gap_cone.hpp').read_bytes()).hexdigest()[:16]
    for i in range(parts):
        expected=''.join(data[i*width:(i+1)*width])
        record=scratch/f'{name}-{fingerprint}-{i}.log'
        if not record.exists() or record.read_text()!=expected:
            out=command([exe,n,i,parts])
            assert out==expected,(i,out,expected)
            record.write_text(out)
    print(reference,'all chunks matched',flush=True)
    return exe

def line():
    exe=chunks('line_search',9,16,'line9.log')
    for n,counts in [(6,(527,5,106)),(7,(21762,99,3416)),(8,(1022224,819,114868))]:
        out=command([exe,n]).strip().split()
        assert tuple(int(out[out.index(k)+1]) for k in ('nodes','pair_leaves','concrete_tests'))==counts

def circle():
    chunks('circle_search',6,8,'circle6.log')

def moser():
    paths={}
    # (canonical populations tested, distinct hash buckets, colliding populations,
    #  rank-deficient populations), before dropping the constant histogram.
    expected={(7,27):(26484,26463,36,105),(7,32):(65916,65915,2,2),
              (9,32):(1425893,1425738,320,218),
              (11,27):(3167504,3167486,31,359),(11,32):(13378802,13378020,1353,12234)}
    for m in (7,9,11):
        exe=compile_solver('residues',[f'-DMODULUS={m}'])
        for n in (27,32):
            if (m,n) not in expected:continue
            log=command([exe,n])
            path=scratch/f'residues-{m}-{n}.txt';path.write_text(log);paths[m,n]=path
            rows=log.splitlines()
            first=rows[0].split()
            assert tuple(map(int,(first[2],first[5],first[8],first[10])))==expected[m,n]
            exceptional={tuple(map(int,l.split()[1:])) for l in rows if l.startswith(('col ','def '))}
            primitive={c for c in exceptional if max(c)<n}
            if m==11:assert all(min(c)>0 for c in primitive)
            if (m,n)==(11,27):assert max(map(max,primitive))==7
            if (m,n)==(7,32):assert primitive=={(8,4,4,4,4,4,4),(2,5,5,5,5,5,5)}
            print(rows[0],flush=True)
    exe=compile_solver('window')
    for n,p,q,left in [(27,11,7,27042138),(32,7,9,650143)]:
        out=command([exe,n,17,paths[p,n],paths[q,n]]).strip()
        assert f'filtered {left} full comparisons 0' in out
        print(out,flush=True)
    for n in (27,32):
        print(command([sys.executable,here/'padding.py',n,8]),end='')

if __name__=='__main__':
    targets={'line':line,'circle':circle,'moser':moser}
    for target in sys.argv[1:] or targets:
        targets[target]()
