"""Exact 7 by 9 fixture, Python standard library, under 1 s and 30 MiB."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product

directions = [(1,0),(0,1),(2,3),(3,4)]
points = list(product(range(7), range(9)))
g = Counter()
multiplicity = Counter()
for bits in product(range(2),repeat=4):
    p = tuple(sum(b*d[i] for b,d in zip(bits,directions)) for i in (0,1))
    g[p] += (-1)**sum(bits)
    multiplicity[p] += 1
assert {p:n for p,n in multiplicity.items() if n>1} == {(3,4):2}
ghost = [g[p] for p in points]
assert Counter(ghost) == {1:8,-1:6,-2:1,0:48}
binary = [int(v>0) for v in ghost]
rows = []
for a,b in directions:
    ids = [a*y-b*x for x,y in points]
    rows += [[i for i,k in enumerate(ids) if k==t] for t in sorted(set(ids))]

def project(x):
    return [sum(x[i] for i in row) for row in rows]

assert project(ghost) == [0]*92
# With the first coordinate pinned, singleton equations propagate to every
# coordinate. This gives rank 62 independently of binary constraints or SVD.
known = {0}
while True:
    missing = [set(r)-known for r in rows]
    more = set().union(*(s for s in missing if len(s)==1))
    if not more:
        break
    known |= more
assert len(known)==63 and ghost[0]==1 and ghost[31]==-2
# The four possible binary choices at these two sites force zero displacement.
assert [a for a in (0,-1) if -2*a in (0,1)]==[0]
dot = sum(b*g for b,g in zip(binary,ghost))
norm = sum(v*v for v in ghost)
assert (dot,norm)==(8,18)
central = [b-Q(dot,norm)*g for b,g in zip(binary,ghost)]
# In increasing intercept order for each of the four successive views.
dual9 = [
    4,4,0,0,0,0,0,0,0,-6,-6,0,0,0,0,0,
    2,2,2,6,2,6,6,16,6,62,52,42,36,26,21,15,12,5,5,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    -10,0,0,-20,-10,0,-62,-56,-46,-42,-36,-30,-21,-16,-15,-11,-4,-1,-5,0,5,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
assert len(dual9)==len(rows)
assert [Q(sum(z for z,r in zip(dual9,rows) if i in r),9) for i in range(63)]==central
assert project(central)==project(binary)
assert central[31]==Q(8,9)
assert [i for i in range(63) if round(central[i])!=binary[i]]==[31]
rounded = [int(v > Q(1,2)) for v in central]
radius2 = sum((v-b)**2 for v,b in zip(central,binary))
nearest2 = sum((v-r)**2 for v,r in zip(central,rounded))
assert (radius2,nearest2)==(Q(32,9),Q(25,9))
costs = sorted(abs(1-2*v) for v in central)
assert sum(costs[:7])<=radius2-nearest2<sum(costs[:8])
# All possibilities on the support up to permutations of equal coefficients.
failures=[]
for plus,minus,double in product(range(9),range(7),range(2)):
    dot=plus-minus-2*double
    assert abs(dot)<=8
    assert (round(double+Q(dot,9))!=double)==(abs(dot)>=5)
    bad=int(double+Q(dot,9)>Q(1,2))!=double
    assert bad==((double==0 and dot>=5) or (double==1 and dot<=-5))
    if bad:
        failures.append(plus+minus+double)
assert min(failures)==4
print('Rank 62, unique binary solution, exact dual checked; pixel (3,4) rounds 8/9 to 1.')
