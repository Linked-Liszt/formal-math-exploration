"""Replay independent internal implementations with every scratch override local."""
from pathlib import Path
import importlib.util
import os
import sys
import runpy
import json
W=Path(os.environ['TMPDIR'])
root=Path(__file__).resolve().parents[2]
if sys.argv[1]=='39':
    D=root/'fuglede-three-dim'
    sys.path.insert(0,str(D))
    import certify_profiles as p,certify_triples as c,certify_lift as l
    for mod in (p,c,l):mod.SCRATCH=W
    for path in sorted((D/'certificates').glob('profiles-*.json')):
        mask,h,*_=json.loads(path.read_text())
        p.certify(tuple(mask),h,False)
    c.run(False)
    l.run(False)
    sys.path.insert(0,str(D/'crosscheck'))
    import geometry
    geometry.scratch=W
    runpy.run_path(str(D/'crosscheck/trees.py'),run_name='__main__')
elif sys.argv[1]=='26':
    D=root/'fuglede-finite-groups'
    sys.path.insert(0,str(D/'crosscheck'))
    runpy.run_path(str(D/'crosscheck/profiles.py'),run_name='__main__')
