"""Run under one 6 GiB scope after nine.py. Argument is its checkpoint directory."""
from collections import defaultdict
from hashlib import sha256
from math import comb
from pathlib import Path
import subprocess
import sys

s=Path(sys.argv[1])
rows=(s/'all.txt').read_text().splitlines()
assert rows and len(rows)==len(set(rows))
groups=defaultdict(list)
for v in rows:
    assert v.startswith('+') and set(v)<={'+','-','.'}
    d=[int(c=='+')-int(c=='-') for c in v]
    assert all(sum(a*comb(i,j) for i,a in enumerate(d))==0 for j in range(9))
    v=v.rstrip('.')
    groups[len(v)].append(v)
print('core histogram',sorted((n,len(g)) for n,g in groups.items()))
print('sorted padded SHA256',sha256(('\n'.join(sorted(rows))+'\n').encode()).hexdigest())
exe=s/'prime-fill'
subprocess.run(['g++','-O3','-std=c++20','results/eight-deck-collision/families.cpp','-o',exe],check=True)
for n,g in sorted(groups.items()):
    p=s/f'prime-{n}.ok'
    if not p.exists():
        tmp=p.with_suffix('.part')
        with tmp.open('w') as out:
            subprocess.run([exe,str(n),'9','all'],input='\n'.join(g)+'\n',text=True,stdout=out,check=True)
        tmp.replace(p)
    lines=p.read_text().splitlines()
    assert lines[-1].startswith(f'DONE {n} 9 ') and not any(x.startswith('PAIR') for x in lines)
assert (s/'pairs').read_bytes()==b''
print('two independent signed-difference completion solvers exclude every listed input')
