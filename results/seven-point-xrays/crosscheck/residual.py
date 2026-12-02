"""Independent residual formulation; inputs are the rows from supports.cpp."""
from collections import Counter
from functools import cmp_to_key
from itertools import combinations, product
from math import gcd
from pathlib import Path
import json
import sys


def cross(a,b):
    return a[0]*b[1]-a[1]*b[0]


def side(a,b,c):
    return cross((b[0]-a[0],b[1]-a[1]),(c[0]-a[0],c[1]-a[1]))


def orientation(p):
    x,y=p
    d=gcd(x,y)
    return (x//d,y//d)


def polar(a,b):
    ha = a[1]<0 or (a[1]==0 and a[0]<0)
    hb = b[1]<0 or (b[1]==0 and b[0]<0)
    if ha!=hb: return int(ha)-int(hb)
    return -cross(a,b)


def read(n,file):
    records={}
    for line in file.read_text().splitlines():
        sites,ps=line.split(' -1 ',1)
        v=tuple(divmod(int(i),n) for i in sites.split())
        c=iter(map(int,ps.split()))
        records[v]=tuple(sorted(zip(c,c)))
    return records


def images(v,ps):
    w=max(x for x,y in v); h=max(y for x,y in v)
    for swap,flipx,flipy in product(range(2), repeat=3):
        def move(p):
            x,y=p
            a,b=(w-x if flipx else x,h-y if flipy else y)
            return (b,a) if swap else (a,b)
        yield tuple(sorted(map(move,v))),tuple(sorted(map(move,ps)))


def compare(records,folder):
    seen=set()
    for file in folder.glob('*.json'):
        for v,ps in json.loads(file.read_text()):
            v=tuple(map(tuple,v))
            if v in seen: continue
            for u,c in images(v,ps):
                assert records[u]==c
                seen.add(u)
    assert len(records)==len(seen)


class Dimacs:
    def __init__(self):
        self.n=0
        self.rows=[]

    def var(self):
        self.n+=1
        return self.n

    def grid(self,pts):
        occ={p:self.var() for p in pts}
        for q in pts:
            # Normals perpendicular to sight lines delimit open cells of
            # constant strict sign; test one interior normal per cell.
            walls=set()
            for p in pts:
                if p==q: continue
                dx,dy=orientation((p[0]-q[0],p[1]-q[1]))
                walls.update(((dy,-dx),(-dy,dx)))
            seq=sorted(walls,key=cmp_to_key(polar))
            clause=[occ[q]]
            for a,b in zip(seq,seq[1:]+seq[:1]):
                nx,ny=a[0]+b[0],a[1]+b[1]
                take=self.var();clause.append(take)
                for p in pts:
                    if nx*(p[0]-q[0])+ny*(p[1]-q[1])<0:
                        self.rows.append([-take,-occ[p]])
            self.rows.append(clause)
        return occ

    def write(self,file):
        with file.open('w') as f:
            print('p cnf',self.n,len(self.rows),file=f)
            for row in self.rows: print(*row,0,file=f)


def missing(n,ps):
    m=len(ps)
    mult=max(sum(side(p,q,s)==0 for s in ps) for p,q in combinations(ps,2))
    if mult==m:
        if m==(4 if n==10 else 3): return 'avoid'
    elif n<=3 and m==3: return 'all'
    elif n<=6 and m==4: return 'all'
    elif m==4: return 'all' if mult==3 else 'exterior'
    elif m==5: return 'all'
    return None


def generate(n,records,file,placement=missing):
    f=Dimacs()
    pts=list(product(range(n),repeat=2))
    a,b=f.grid(pts),f.grid(pts)
    diff={p:f.var() for p in pts}
    for p in pts:
        # Forbid each inconsistent truth-table row of d = (a != b).
        for x,y in product([0,1],repeat=2):
            f.rows.append([(-1 if x else 1)*a[p],(-1 if y else 1)*b[p],
                           (1 if x!=y else -1)*diff[p]])
    selectors=[]
    branch_count=0
    visited=set()
    for v,cs in sorted(records.items()):
        if v in visited: continue
        visited.update(u for u,_ in images(v,cs))
        branches=[]
        for m in range(3,min(5,len(cs))+1):
            for ps in combinations(cs,m):
                mode=placement(n,ps)
                if not mode: continue
                forbidden=set(ps) if mode=='exterior' else set()
                if mode=='avoid':
                    forbidden={z for z in pts if any(not side(s,t,z) for s,t in combinations(ps,2))}
                if forbidden.intersection(v): continue
                chosen=f.var()
                branches.append(chosen)
                for p in forbidden.intersection(pts): f.rows.append([-chosen,-a[p]])
                for p in ps:
                    pending=set(v)
                    while pending:
                        x=min(pending)
                        row={y for y in pending if not side(p,x,y)}
                        pending-=row
                        assert len(row)%2==0
                        for majority in combinations(sorted(row),1+len(row)//2):
                            for sign in (-1,1):
                                f.rows.append([-chosen,*[sign*a[z] for z in majority]])
        if branches:
            choose=f.var()
            selectors.append(choose)
            branch_count+=len(branches)
            f.rows.append([-choose,*branches])
            f.rows.append([-choose,a[v[0]]])  # color exchange
            for p in pts: f.rows.append([-choose,(1 if p in v else -1)*diff[p]])
    f.rows.append(selectors)
    f.write(file)
    print(n,Counter(map(len,records.values())),len(selectors),branch_count,f.n,len(f.rows),flush=True)


if __name__=='__main__':
    folder=Path(sys.argv[1])
    for n in map(int,sys.argv[2:]):
        records=read(n,folder/f'supports{n}')
        if n==10: compare(records,folder/'c10')
        generate(n,records,folder/f'alt{n}.cnf')
