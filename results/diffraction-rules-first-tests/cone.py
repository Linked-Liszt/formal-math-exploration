"""Exact rational ray weights and plane scores for the finite cone benchmark."""
from fractions import Fraction as Q
from itertools import product
from math import lcm,gcd
import csv
from pathlib import Path
S=[tuple(sign*v for v in s) for s in ((4,0,0),(0,4,0),(0,0,4),(4,3,0),(3,0,4),(0,4,3)) for sign in (1,-1)]
vox=list(product((-1,0),repeat=3))
normals=[v for v in product((-1,0,1),repeat=3) if next((x for x in v if x),0)==1]

def rays(s,size):
    axis=next(i for i,x in enumerate(s) if abs(x)==4)
    for offsets in product((-1,1) if size==2 else (-2,0,2),repeat=2):
        it=iter(offsets)
        d=[-2*x+(0 if i==axis else next(it)) for i,x in enumerate(s)]
        row=[]
        for v in vox:
            low,high=Q(0),Q(1)
            for x,step,z in zip(s,d,v):
                if step:
                    a,b=sorted((Q(z-x,step),Q(z+1-x,step)))
                    low,high=max(low,a),min(high,b)
                elif not(z<=x<z+1 or x==z+1==1):
                    high=0
            row.append(max(Q(0),high-low))
        yield tuple(int(x*lcm(*(y.denominator for y in row))) for x in row)

def basis(rows):
    piv={}
    for row in rows:
        v=list(row)
        for j in sorted(piv):
            if v[j]:
                u=piv[j]
                v=[u[j]*x-v[j]*y for x,y in zip(v,u)]
                g=gcd(*v)
                if g: v=[x//g for x in v]
        j=next((i for i,x in enumerate(v) if x),None)
        if j is not None: piv[j]=v
    return list(piv.values())

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def run(folder):
    angular=[]
    for s in S:
        block=[]
        for v in vox:
            d=[2*x-2*z-1 for x,z in zip(s,v)]
            for n in normals: block.append(Q(dot(d,n)**2,dot(d,d)*dot(n,n)))
        angular.append(block)
    blocks=[[list(rays(s,size)) for s in S] for size in (2,3)]
    with (folder/'cone.csv').open('w') as f:
        out=csv.writer(f)
        out.writerow(['source_mask','E','rank2','zero_cols2','rank3','zero_cols3'])
        def visit(mask,start,bases,scores):
            for i in range(start,len(S)):
                m=mask+(1<<i)
                e=[min(a,b) for a,b in zip(scores,angular[i])]
                bs=[basis(old+blocks[k][i]) if len(old)<8 else old for k,old in enumerate(bases)]
                record=[m,max(e)]
                for b in bs: record.extend([len(b),sum(all(v[j]==0 for v in b) for j in range(8))])
                out.writerow(record)
                visit(m,i+1,bs,e)
        visit(0,0,[[],[]],[Q(1)]*104)
if __name__=='__main__':
    import sys
    run(Path(sys.argv[1]))
