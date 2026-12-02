"""Exact affine orbit augmentation on prime grids. Checkpoints per subset size."""
import argparse
from collections import defaultdict
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
import csv

import pynauty
from census import Grid
from reference.recovery import Group, coset_plan


def enumerate_grid(p,d,maxk,out):
    grid=Grid((p,)*d)
    pts=list(product(range(p),repeat=d))
    lines=set()
    for x in pts:
        for u in pts[1:]:
            lines.add(tuple(sorted(pts.index(tuple((a+t*b)%p for a,b in zip(x,u))) for t in range(p))))
    lines=sorted(lines)
    n=len(pts)
    allpts=set(range(n))
    blocks=set(range(n,n+len(lines)))
    adj=defaultdict(list)
    for index,line in enumerate(lines,n):
        for j in line:
            adj[j].append(index)
            adj[index].append(j)
    def graph(s):
        selected=set(s)
        return pynauty.Graph(n+len(lines),adjacency_dict=adj,
                             vertex_coloring=[selected,allpts-selected,blocks])
    group=Group((p,)*d)
    lines0={group.cyclic(u) for u in pts[1:]}
    subgroups=set(lines0)
    if d==3:
        subgroups.update(frozenset(group.plus(x,y) for x in a for y in b)
                         for a,b in combinations(lines0,2))
    order=n*prod(n-p**i for i in range(d))
    prev=[()]
    for k in range(1,maxk+1):
        file=out/f'{p}pow{d}-k{k}.csv'
        if file.exists():
            with file.open() as f:
                prev=[tuple(map(int,r['sites'].split())) for r in csv.DictReader(f)]
            continue
        layer={}
        for s in prev:
            for i in allpts-set(s):
                t=tuple(sorted((*s,i)))
                layer.setdefault(pynauty.certificate(graph(t)),t)
        prev=list(layer.values())
        total=0
        with file.with_suffix('.partial').open('w') as f:
            w=csv.writer(f)
            w.writerow(['sites','orbit','D','real_known','complex_known'])
            for s in prev:
                _,m,e,_,_=pynauty.autgrp(graph(s))
                stab=int(m)*10**e
                size,rem=divmod(order,stab)
                assert rem==0
                total+=size
                D=(len(grid.sig(s))+1)//2
                result=['-','-']
                if D>k:
                    result=[]
                    for cc in (False,True):
                        if k<=4 or grid.bound(s,s,cc,grid.stabilizer(s,cc)):
                            result.append('yes')
                        else:
                            plan=coset_plan(group,[pts[i] for i in s],sorted(subgroups,key=lambda h:(len(h),sorted(h))))
                            result.append(plan[0] if plan else '?')
                w.writerow([' '.join(map(str,s)),size,D,*result])
                grid.local.cache_clear()
        assert total==comb(n,k)
        file.with_suffix('.partial').replace(file)
        print(p,d,k,len(prev),flush=True)


if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('dir',type=Path)
    a.add_argument('p',type=int)
    a.add_argument('d',type=int)
    a.add_argument('k',type=int)
    v=a.parse_args()
    enumerate_grid(v.p,v.d,v.k,v.dir)
