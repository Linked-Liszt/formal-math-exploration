"""Probe the scope of two submitted entry points, using an in-memory fixture."""
import json
import sys
from pathlib import Path
from unittest.mock import patch

import sympy as s

data = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(data))
sys.path.insert(0,str(data/'reference'))
import vinzant
from retrieval import decode_projection_data

frame = json.loads((data/'vinzant.json').read_text())
altered = [[[0,0]]*4 for _ in range(4)] + frame[4:]
original = Path.read_text

def replace_frame(path, *args, **kwargs):
    if path == data/'vinzant.json':
        return json.dumps(altered)
    return original(path,*args,**kwargs)

with patch.object(Path,'read_text',replace_frame):
    vinzant.check()
print('Control accepted a frame with its four coordinate rows erased.')

matrices = [s.Matrix(a) for a in json.loads((data/'projections.json').read_text())]
average = (matrices[0]+matrices[1])/2
assert average**2 != average
matrices[0] = average
x = s.Matrix([4,3,2,1,0,-1])
q = decode_projection_data(matrices,[(x.T*a*x)[0] for a in matrices])
y = s.Matrix([s.re(z) for z in q]+[s.im(z) for z in q])
assert y==x or y==-x
print('Decoder accepts nonidempotent rows in the same polynomial span.')
