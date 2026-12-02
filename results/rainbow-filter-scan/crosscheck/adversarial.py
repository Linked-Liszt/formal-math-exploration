"""Black-box regression probes. 'Observed' assertions reproduce current limitations."""
from fractions import Fraction as Q
from pathlib import Path
from math import pi, acos, degrees
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'reference'))
from rainbow import Scan, DipSet, Interval, minimum_hits, intersect, unit, dot, cross
from exact_inverse import invert
from minimum import feasible, bracket

u,w=(1000,211,115),(1000,110,110)
duration=acos(dot(unit(u),unit(w)))
s=Scan((5,25),cross(w,u),u,(0,.99*duration))
assert any(i.contains(5.276807253532299) for i in s.gaps())
print("1% shortened, binary64 gaps:",s.gaps())
print("great circle / radian-bound in degrees",degrees(duration),degrees(.092))

# Single rational tangent versus two roots, one at each closed endpoint.
args=((2,Q(11,5)),1,(0,0,-1),(1,1,0),(-Q(1,10),Q(1,10)))
assert invert(*args,[0],complete=True)==[Q(3,2)]
single=invert(*args,[Q(1,10)])
assert single and not invert(*args,[Q(1,10)],complete=True)
assert invert(*args,[-Q(1,10),Q(1,10)],complete=True)==single
assert not feasible('2.2','2.3',1,0,geometry=((0,0,-1),(1,0,0)),timeout_ms=5000)
assert feasible('2.2','2.3',1,Q(1,2),geometry=((0,0,-1),(1,0,0)),timeout_ms=5000)
assert bracket('1.73','1.8',1,2) is None

s=Scan((2,15),(2,3,5),(4,0,1),(-pi,pi),constant=1,keep=lambda f:f==(1,1,1))
b=s.bands[0]
print("single true tangent",b.phase,b.energy(b.phase),s.dips(b.energy(b.phase)),
      s.invert(DipSet((b.phase,)),complete=True))
assert len(s.dips(b.energy(b.phase)).angles)==2

def one(scale):
    return Scan((2,5),(0,0,-scale),(scale,0,0),(0,pi/2),constant=1,
                keep=lambda f:f==(1,1,1))
s=one(1)
print("empty complete record at nominal endpoint",s.gaps(),s.dips(3))
assert any(i.contains(3) for i in s.gaps()) and s.dips(3).angles
print("rescaled input band map",one(1e-210).band_map())
assert s.band_map() and not one(1e-210).band_map()
# Positive singleton prior / fully open empty singleton.
s=Scan((3,3),(1,0,0),(1,0,0),(0,1),constant=1)
assert s.dips(3).whole
print("empty-prior minimum",minimum_hits(s,[(1,0)],Interval(3,3,False,False)))
print("intersection of empty singleton",intersect(Interval(3,3),Interval(3,3,False,False)))
assert minimum_hits(s,[(1,0)],Interval(3,3,False,False))==(0,)
