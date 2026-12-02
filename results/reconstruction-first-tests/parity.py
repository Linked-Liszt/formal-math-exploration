"""Independent padded 78 check from the earlier streamed parity join.
Run from repo root under one 6 GiB scope. Preserve the checkpoint directory to resume.
C++ changes split the *scanned* quarter into 81 prefixes and share the lookup across workers.
"""
from pathlib import Path
from hashlib import sha256
import subprocess
import sys

s=Path(sys.argv[1])
s.mkdir(parents=True,exist_ok=True)
exe=s/'parity'
subprocess.run(['g++','-std=c++20','-O3','-fopenmp','-DORDER_NINE',Path(__file__).with_name('parity.cpp'),'-o',exe],check=True)
for i,stage in enumerate(['even','odd']):
    if not all((s/f'{i}s{q}.ok').exists() for q in range(81)):
        subprocess.run([exe,'78',s,stage],check=True)
    print(stage,sum(int((s/f'{i}s{q}.ok').read_text()) for q in range(81)),flush=True)
rows=[]
for i in range(128):
    p=s/f'match-{i}.ok'
    if not p.exists():
        tmp=p.with_suffix('.part')
        with tmp.open('w') as out:
            subprocess.run([exe,'78',s,str(i)],check=True,stdout=out)
        tmp.replace(p)
    lines=p.read_text().splitlines()
    assert lines[-1]==f'MATCH 78 {i} {len(lines)-1}'
    rows.extend(lines[:-1])
assert len(rows)==len(set(rows))==4081
digest=sha256(('\n'.join(sorted(rows))+'\n').encode()).hexdigest()
print('sorted padded SHA256',digest)
assert digest=='7e1afd7afeaa03e4b36d53ea7a0e09de30febb8e893abc6c0d86f5b95cbb0da9'
if len(sys.argv)>2:
    assert sorted(rows)==sorted(Path(sys.argv[2]).read_text().splitlines())
