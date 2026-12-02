"""Exactly lattice-convex tight shapes up to translation and inversion."""
from collections import defaultdict
from itertools import product
import csv
from pathlib import Path
from images import positions,key

def turn(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def hull(pts):
    def chain(xs):
        stack=[]
        for p in xs:
            while len(stack)>1 and turn(*stack[-2:],p)<=0: stack.pop()
            stack.append(p)
        return stack[:-1]
    return chain(pts)+chain(reversed(pts))

def run(folder):
    with (folder/'support.csv').open('w') as f:
        out=csv.writer(f)
        out.writerow(['h','w','k','shapes','support_fibres','split_fibres','mask_A','mask_B'])
        for h,w in product(range(2,5),range(2,6)):
            if h==4 and w==5: continue
            groups=defaultdict(lambda:defaultdict(list))
            for m in range(1,1<<(h*w)):
                pts=positions(m,h,w)
                if min(i for i,j in pts) or min(j for i,j in pts) or max(i for i,j in pts)!=h-1 or max(j for i,j in pts)!=w-1: continue
                if m>sum(1<<(h*w-1-i*w-j) for i,j in pts): continue
                H=hull(pts)
                if len(H)<3: continue
                if any(not(m>>(i*w+j)&1) and all(turn(H[k-1],q,(i,j))>=0 for k,q in enumerate(H)) for i,j in product(range(h),range(w))): continue
                g=key(pts,h,w,False)
                diff=frozenset((x-u,y-v) for x,y in pts for u,v in pts)
                groups[len(pts)][diff].append((m,g))
            for k,bydiff in sorted(groups.items()):
                pairs=[]
                for group in bydiff.values():
                    pair=next(((group[0][0],m) for m,g in group if g!=group[0][1]),None)
                    if pair: pairs.append(pair)
                out.writerow([h,w,k,sum(map(len,bydiff.values())),len(bydiff),len(pairs),*min(pairs,default=('',''))])
if __name__=='__main__':
    import sys
    run(Path(sys.argv[1]))
