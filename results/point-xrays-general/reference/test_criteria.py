"""Run with one fresh scratch directory argument."""
from pathlib import Path
import sys
import json
from criteria import decide, HERE, OLD, verify, transport, area
from octagon import square
from baseline import transforms
from itertools import combinations

def main(dest):
    tri = [(0,0),(1,0),(0,1)]
    w = decide(tri)['witness']
    assert w['red']==[(15,18),(40,45),(7,8)] and verify(w)
    for name in ('seven','twelve'):
        old = json.loads((OLD/(name+'.json')).read_text())
        assert verify(decide(old['sources'])['witness'])
    for s in ([(0,0)],[(2,2),(-1,9)]):
        assert verify(decide(s)['witness'])
    assert decide([(i,0) for i in [0,1,2,5]]+[(0,1)])['status'].startswith('determines')
    assert decide([(i,0) for i in [0,1,2,5]])['status'].startswith('determines')
    for invalid in ([],[(1,1),(1,1)],[(True,0)],[[2]],['34']):
        try: decide(invalid)
        except ValueError: pass
        else: raise AssertionError(invalid)
    for size,scale in ((4,21),(5,15)):
        for k in (1,scale-1,scale):
            line=[(k*t,0) for t in (range(4) if size==4 else (-3,-1,0,1,3))]
            result=decide(line)
            if k==scale: assert verify(result['witness'])
            else: assert 'vertex_certificate' in result
    mixed=[(-45,0),(-15,0),(0,0),(15,0),(45,0),(1,1)]
    assert 'vertex_certificate' in decide(mixed)
    src = [(0,0),(0,1),(1,0),(1,1)]
    for s in (src,[(0,0),(9,3),(5,9),(4,4)],[(0,0),(1,0),(2,0),(1,1)]):
        res = decide(s)
        w = res.get('witness') or res['dilated_witness']
        d = res.get('dilation',1)
        assert list(map(tuple,w['sources']))==[(d*x,d*y) for x,y in s] and verify(w)
    from fractions import Fraction as Q
    r,b=square(2,Q(2,3),3)
    seed=json.loads((HERE/'witness-square84.json').read_text())
    for k,pts in [('red',r),('blue',b)]:
        assert seed[k]==[[84*x,84*y] for x,y in pts]
    assert verify(decide(seed['sources'])['witness'])
    # Finite image of {infinity,-3,-1,0,1,3} by 840/(t+4).
    ts=[0,840,280,210,168,120]
    s=[(7+2*t,-4+3*t) for t in ts]
    w=decide(s)['witness']
    assert w['sources']==s and verify(w)
    assert decide(src,(2,5,3,6),dest/'excluded')['status']=='excluded in box'
    pos=json.loads((OLD/'box4.json').read_text())['3/2/avoid']
    assert decide(pos['sources'],(0,3,0,3),dest/'positive')['status']=='collision'
    bad=dict(seed,red=[*seed['red'][1:],seed['blue'][0]])
    try: verify(bad)
    except ValueError: pass
    else: raise AssertionError('corruption accepted')
    print('reference checks passed')

if __name__=='__main__':
    main(Path(sys.argv[1]))
