"""Enumerate noncollinear difference supports for a pair of distinct lattice sources."""
from collections import defaultdict, Counter
from itertools import combinations, product
from math import gcd
from pathlib import Path
import argparse, json
from verify import det


def line(p,q):
    a,b=p[1]-q[1],q[0]-p[0]
    d=gcd(a,b)
    if (a,b)<(0,0): d=-d
    a,b=a//d,b//d
    return a,b,a*p[0]+b*p[1]


def intersect(l,m):
    a,b,c=l
    u,v,w=m
    d=a*v-b*u
    x,y=c*v-b*w,a*w-c*u
    if d and x%d==0 and y%d==0:
        return x//d,y//d


def indices(mask):
    while mask:
        bit=mask & -mask
        yield bit.bit_length()-1
        mask-=bit


def pencils(pts):
    lines={}
    for (i,p),(j,q) in combinations(enumerate(pts),2):
        l=line(p,q)
        lines[l]=lines.get(l,0) | (1<<i) | (1<<j)
    thru=defaultdict(set)
    for l,m in combinations(lines,2):
        p=intersect(l,m)
        if p is not None: thru[p].update((lines[l],lines[m]))
    bits={p:1<<i for i,p in enumerate(pts)}
    result={}
    for p,rows in thru.items():
        rows=[r & ~bits.get(p,0) for r in rows]
        rows=tuple(sorted(r for r in rows if r.bit_count()>1))
        if len(rows)>=2: result[p]=rows
    return result


def kernel(rows,mask):
    # Echelon elimination of homogeneous parity constraints on live columns.
    pivot={}
    for r in rows:
        r &= mask
        while r:
            i=r.bit_length()-1
            if i not in pivot:
                pivot[i]=r
                break
            r ^= pivot[i]
    for j in indices(mask):
        if j in pivot: continue
        v=1<<j
        for i,r in sorted(pivot.items()):
            if (r&v).bit_count()%2: v |= 1<<i
        yield v


def reps(s,n):
    x,y=s
    return min((u,v) for a,b in ((x,y),(y,x))
               for u in (a,n-1-a) for v in (b,n-1-b))


def norm(points):
    x=min(a for a,b in points)
    y=min(b for a,b in points)
    return tuple(sorted((a-x,b-y) for a,b in points))


def good(points):
    # For an actual parity support every pencil has only even-size blocks.
    return [p for p,rows in pencils(points).items()
            if sum(rows)==(1<<len(points))-1 and all(r.bit_count()%2==0 for r in rows)]


def run(n,folder):
    folder.mkdir(parents=True,exist_ok=True)
    pts=list(product(range(n),repeat=2))
    src=pencils(pts)
    records=sorted((sum(row).bit_count()-len(row), reps(p,n),p,sum(row),row)
                   for p,row in src.items())
    print(n,'candidate centers',len(src),flush=True)
    for k,(_,rep,p,live,rows) in enumerate(records):
        if rep!=p: continue
        path=folder/f'{k}.json'
        if path.exists(): continue
        seen=set()
        output={}
        for j in range(k+1,len(records)):
            _,_,q,live2,rows2 = records[j]
            mask=live&live2
            if mask.bit_count()<4: continue
            basis=list(kernel(rows+rows2,mask))
            bases=[basis]
            if len(basis)>4:
                # Every recorded system has a third center later in the order
                # when this prefix is its two least centers.
                active=0
                for v in basis: active |= v
                bases=(kernel(rows+rows2+rows3,active&live3)
                       for _,_,_,live3,rows3 in records[j+1:])
            span=set()
            for sub in bases:
                part=[0]
                for v in sub: part += [s^v for s in part]
                span.update(part)
            for s in span:
                if s in seen: continue
                seen.add(s)
                v=[pts[i] for i in indices(s)]
                if len(v)<4 or all(det(v[0],v[1],a)==0 for a in v[2:]): continue
                v=norm(v)
                if v in output: continue
                centers=good(v)
                if len(centers)>=3: output[v]=centers
        data=[[v,c] for v,c in output.items()]
        tmp=path.with_suffix('.part')
        tmp.write_text(json.dumps(data))
        tmp.replace(path)
    out={tuple(map(tuple,v)):c for f in folder.glob('*.json') for v,c in json.loads(f.read_text())}
    print('normalized support counts by number of parity sources',Counter(map(len,out.values())))
    return out


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('side',type=int)
    ap.add_argument('checkpoint',type=Path)
    args=ap.parse_args()
    run(args.side,args.checkpoint)
