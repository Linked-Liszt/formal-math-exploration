"""A baseline-disjoint rational P-polygon can have an interior fifth pencil."""
from fractions import Fraction as F
from math import lcm
from itertools import product
from geometry import det, hull, edges, scan
from criteria import verify

v=[(a*x,b*y) for a,b in product((-1,1),repeat=2) for x,y in [(1,2),(2,1)]]
ds=[(1,0),(0,1),(1,1),(1,-1)]
def transform(x,y,z):
    den=10*z+x+2*y
    return F(x,den),F(y,den)
q=[transform(x,y,1) for x,y in v]
base=[transform(x,y,0) for x,y in ds]
p=(0,0)
assert all(x+2*y==1 for x,y in base) and all(x+2*y<1 for x,y in q)
assert len(hull(q))==8 and all(det(a,b,p)>0 for a,b in edges(hull(q)))
assert all(sum(det(s,t,u)==0 for u in q)==2 for s in base+[p] for t in q)
den=lcm(*(s.denominator for a in q+base for s in a))
print('rational P-octagon; multiply by',den,'for integral sources and vertices')

# A proper whole-line collision at a single interior source. The compact
# verifier intentionally uses oriented rays. Common sites cancel.
A=[(-1,1),(1,1)]
B=[(-1,-1),(1,-1)]
assert scan(A,p,False)==scan(B,p,False) and scan(A,p,True)!=scan(B,p,True)
try: verify(dict(red=A,blue=B,sources=[p]))
except ValueError as e: print('whole-line-only specimen pair rejected:',e)
else: raise AssertionError()
