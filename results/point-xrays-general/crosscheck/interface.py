"""Adversarial API and CLI controls. Each solver run gets a fresh directory."""
import json, os, subprocess, sys, tempfile
from pathlib import Path
from geometry import R, check, det, hull, edges
from criteria import decide, verify

scratch=Path(os.environ['TMPDIR'])
assert scratch.name=='referee-point-xrays-general'
dest=Path(tempfile.mkdtemp(dir=scratch))
cli=R/'reference/criteria.py'
for invalid in ([(0,2),(0,2)],[(0,0,1)],[(False,3)],[]):
    try: decide(invalid)
    except ValueError as e: print('rejected',invalid,str(e))
    else: raise AssertionError(invalid)
    run=subprocess.run([sys.executable,str(cli),json.dumps(invalid)],text=True,capture_output=True)
    assert run.returncode and 'Traceback' in run.stderr

seed=json.loads((R/'witness-square84.json').read_text())
s=(-84,-117)
assert all(det(a,b,s)>0 for a,b in edges(hull(map(tuple,seed['red']+seed['blue']))))
for new_sources in ([s],[s,(0,0)]):
    try: verify(dict(seed,sources=new_sources))
    except ValueError as e: print('interior source rejected',str(e))
    else: raise AssertionError(new_sources)

for ts in ([0,1,2,5],range(7),[0,1,2,3,4,5]):
    assert decide([(t,-t) for t in ts])['status'].startswith('determines')
assert 'vertex_certificate' in decide([(t,0) for t in [0,1,2,3]])
assert 'vertex_certificate' in decide([(t,0) for t in [0,1,2,3]]+[(1,2)])
s=[(0,0),(0,1),(1,0),(1,1)]
res=decide(s)
print('unit square',res['status'],res['dilation'])
assert res['status']=='unresolved at supplied scale'
r=subprocess.run([sys.executable,str(cli),json.dumps(s),'--output',str(dest/'cli')],capture_output=True,text=True,check=True)
row=json.loads(r.stdout)
assert row['status']=='excluded in box' and row['box']==[-2,2,-2,2] and row['dilation']==res['dilation']
p=json.loads((R.parent/'seven-point-xrays/box4.json').read_text())['3/2/avoid']['sources']
row=decide(p,(0,3,0,3),dest/'positive')
assert row['status']=='collision'
from geometry import scan,pick
A,B=[list(map(tuple,row[k])) for k in ('A','B')]
assert A!=B and all(pick(hull(g))==len(g) for g in (A,B))
assert all(scan(A,t,False)==scan(B,t,False) for t in p)
from itertools import combinations
assert all(det(t,u,v) for t,u in combinations(p,2) for v in A+B)
# Default interpreter digit cap: a valid certificate fails formatting.
ts=[0,1,2,10**5000+1]
try: decide([(t,0) for t in ts])
except ValueError as e: print('VALID API input failed:',str(e))
else: print('digit cap disabled in this environment')
print('inconsistent invalid-box handling:',decide([(t,0) for t in [0,1,2,5]],(3,-1,2,-2))['status'])
