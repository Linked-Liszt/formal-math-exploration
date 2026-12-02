"""Supplement to Zhou v5 at p=2. Test the one remaining size in C4 x C4."""
from itertools import combinations, product

points=list(product(range(4),repeat=2))
# Translation of either six-set preserves its nonzero Fourier zeros/differences.
zero_masks=set()
difference_masks=set()
for other in combinations(points[1:],5):
    a=((0,0),)+other
    diff={((x-u)%4,(y-v)%4) for x,y in a for u,v in a if (x,y)!=(u,v)}
    difference_masks.add(sum(1<<points.index(t) for t in diff))
    good=0
    for i,(s,t) in enumerate(points[1:],1):
        residues=[(s*x+t*y)%4 for x,y in a]
        if residues.count(0)==residues.count(2) and residues.count(1)==residues.count(3):
            good |= 1<<i
    zero_masks.add(good)
assert all(d & ~z for d,z in product(difference_masks,zero_masks))
print('C4 x C4, size 6: no compatible masks;',len(difference_masks),'difference masks,',
      len(zero_masks),'Fourier-zero masks')
