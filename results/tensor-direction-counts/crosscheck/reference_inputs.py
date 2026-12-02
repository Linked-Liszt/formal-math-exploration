"""Black-box probes, including numerical failure demonstrations."""
from fractions import Fraction
from pathlib import Path
import sys
import mpmath as mp
import sympy as sp

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from reference.saxs import saxs, ordinary_worst, X
from reference.texture import texture, minimum_subsets

axes=[(1,0,0),(0,1,0),(0,0,1)]
cones=[(a,Fraction(1,4)) for a in axes]
tetra=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
bad=saxs(4,axes[0],cones=[(a,Fraction(1,100)) for a in tetra])
assert (bad['count'],bad['rank'])==(4,14)
assert saxs(2,(1,-1,0),cones=cones)['count']==4
assert saxs(2,(2,1,0),cones=[cones[0]]*4)['rank']==0
assert ordinary_worst([(1,1,1),(2,1,3),(3,2,4),(6,4,8)])==1
r=saxs(4,(1,1,1),[(1,-1,0),(2,-2,0),(1,0,-1),(1,1,1)])
assert (r['rank'],len(r['multipliers']))==(9,6)
ratio=sp.cancel(r['factor']/((X[0]-X[1])*(X[0]-X[2])))
assert ratio!=0 and ratio.is_number
h=[(3,3,3),(5,1,1)]
# Equal d spacing: separate channels are injective at l=12; their
# unresolved weighted sum supplies only one scalar per sample row.
assert texture(h,12,'O')[0][12]['hidden']==0
assert texture([h[0],(-3,3,-3)],12,'O')[0][12]['hidden']==25
assert minimum_subsets([(0,0,1),(0,0,-5)],12,'D6')==[(0,), (1,)]
for scale in (1,10):
    b=[(scale,0,0),*axes[1:]]
    print('origin; same fixed planes, first normal scale',scale,saxs(2,(0,0,0),b)['kappa'])
for power in (45,90):
    N=10**power
    beams=[(N,N+j,0) for j in range(3)]
    with mp.workdps(250):
        nodes=[mp.mpc(a,b)**2/(a*a+b*b) for a,b,_ in beams]
        vals=list(mp.svd(mp.matrix([[1,z,z*z] for z in nodes]), compute_uv=False))
        print('independent condition', power, mp.nstr(vals[0]/vals[-1],10))
    try:
        ans=saxs(2,(0,0,1),beams)
    except (ZeroDivisionError,ArithmeticError) as e:
        print('reference',type(e).__name__)
    else:
        print('reference',ans['rank'],ans['kappa'])
