"""Geometric all-bounce certificates. Imports no submitted implementation."""
import ast
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
from fractions import Fraction
import sys

def add(p,q):return tuple(x+y for x,y in zip(p,q))
def sub(p,q):return tuple(x-y for x,y in zip(p,q))
def neg(p):return tuple(-x for x in p)
def scale(k,p):return tuple(k*x for x in p)
def turn(p):return -p[1],p[0]
def cross(p,q):return p[0]*q[1]-p[1]*q[0]
def dot(p,q):return p[0]*q[0]+p[1]*q[1]
D=((1,0),(0,1),(-1,0),(0,-1))
RAYS=((1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1),(1,-1))
def tri(*ps):return tuple(sorted(ps))
def cell(c,d,v):return tri(c,add(c,d),add(c,v))
def sector(a,i):return tri(a,add(a,RAYS[i]),add(a,RAYS[(i+1)%8]))
def edges(t):return tuple(combinations(t,2))
def vertices(ts):return {p for t in ts for p in t}

def connected(graph):
    todo=[next(iter(graph))]
    seen=set(todo)
    while todo:
        for q in graph[todo.pop()]-seen:
            seen.add(q)
            todo.append(q)
    return len(seen)==len(graph)

def mirror(p,q):
    d=sub(q,p)
    def reflect(v):
        return add(sub(p,sub(v,p)),scale(Fraction(2*dot(d,sub(v,p)),dot(d,d)),d))
    b=reflect((0,0))
    columns=[sub(reflect(e),b) for e in D[:2]]
    assert all(x.denominator==1 for p in columns for x in p)
    assert cross(*columns)==-1 and all(x%2==0 for x in b)

def certify(ts,posts=frozenset()):
    inc=defaultdict(list)
    for t in ts:
        for e in edges(t):inc[e].append(t)
    wall=defaultdict(set)
    dual={t:set() for t in ts}
    for (p,q),touch in inc.items():
        if len(touch)==2:
            a,b=touch
            dual[a].add(b)
            dual[b].add(a)
        else:
            assert len(touch)==1
            mirror(p,q)
            wall[p].add(sub(q,p))
            wall[q].add(sub(p,q))
    assert connected(dual)
    pts=vertices(ts)
    inside=pts-wall.keys()
    assert {p for p in inside if any(x%2 for x in p)}==posts
    pinch=set()
    split=joins=0
    flats=set()
    for p,rays in wall.items():
        if len(rays)==4:
            pinch.add(p)
            split+=2
            joins+=sum(neg(d) in rays for d in rays)//2
        else:
            assert len(rays)==2
            if cross(*rays):split+=1
            else:flats.add(p)
    assert all(not (x%2 or y%2) for x,y in flats)
    return inside-posts,split,split-joins,1-len(pts)+len(inc)-len(ts),pinch,flats

def masks(rows):
    return {cell((x,y),(dx,0),(0,dy)) for x,y,m in rows
            for i,(dx,dy) in enumerate(RAYS[1::2]) if m>>i&1}

def literals():
    tree=ast.parse((Path(__file__).resolve().parents[1]/'verify.py').read_text())
    return {n.targets[0].id:ast.literal_eval(n.value) for n in tree.body
            if isinstance(n,ast.Assign) and getattr(n.targets[0],'id',None) in ('PINCH','HOLE','DECAGON')}

def from_walls(loops):
    # Label faces of a bounding box by flipping membership across each input wall.
    barriers=set()
    for loop in loops:
        for a,b in zip(loop,loop[1:]+loop[:1]):
            dx,dy=sub(b,a)
            n=max(abs(dx),abs(dy))
            d=dx//n,dy//n
            for _ in range(n):
                q=add(a,d)
                e=tuple(sorted((a,q)))
                assert e not in barriers
                barriers.add(e)
                a=q
            assert a==b
    xs,ys=zip(*(p for l in loops for p in l))
    inc=defaultdict(list)
    for x,y in product(range(min(xs)-1,max(xs)+1),range(min(ys)-1,max(ys)+1)):
        ps=list(product((x,x+1),(y,y+1)))
        ab=[p for p in ps if sum(p)%2==0]
        for c in set(ps)-set(ab):
            t=tri(*ab,c)
            for e in edges(t):inc[e].append(t)
    assert barriers<=inc.keys()
    start=next(ts[0] for ts in inc.values() if len(ts)==1)
    labels={start:0}
    todo=[start]
    while todo:
        t=todo.pop()
        for e in edges(t):
            for u in inc[e]:
                if u==t:continue
                v=labels[t]^(e in barriers)
                if u in labels:assert labels[u]==v
                else:labels[u]=v;todo.append(u)
    return {t for t,v in labels.items() if v}

def module(a,bits):
    ts={sector(a,i) for i in range(8)}
    for d,b in zip(D,bits):
        c=add(a,d)
        ts.add(cell(c,d,scale(2*b-1,turn(d))))
    return ts

def connector(q,d,tip):
    c=add(q,d)
    return {cell(c,neg(d),turn(d)),cell(c,neg(d),neg(turn(d))),cell(c,d,tip)}

def square():
    cfg={(0,0):(0,1,1,1),(0,4):(1,0,1,0),(4,0):(0,0,1,0),(4,4):(0,0,0,1)}
    mods=set.union(*(module(a,b) for a,b in cfg.items()))
    # Try both tip directions on all four connectors. Read the common wing
    # directly off the modules; accept exactly by the optical certificate.
    pieces=[]
    for a in cfg:
        for d in D[:2]:
            if add(a,scale(4,d)) not in cfg:continue
            q=add(a,scale(2,d))
            for v in (turn(d),neg(turn(d))):
                if cell(add(a,d),d,v) in mods:
                    pieces.append([connector(q,v,d),connector(q,v,neg(d))])
    for option in product(*pieces):
        ts=mods.union(*option)
        try:s,n,_,h,p,_=certify(ts)
        except AssertionError:continue
        if (s,n,h,p)==(set(cfg),48,1,set()):return ts
    raise AssertionError('no square')

def is_assembly(ts,sources,flats):
    # Direct Definition 6.1 test. Each piece forced by its C coordinate.
    byc=defaultdict(set)
    for t in ts:
        c,=[p for p in t if sum(p)%2]
        byc[c].add(t)
    mods=[set.union(*(byc[add(s,d)] for d in D)) for s in sources]
    if any(len(mod)!=12 for mod in mods):return False
    occupied=set.union(*mods)
    con=[v for v in byc.values() if not (v&occupied)]
    if any(len(v)!=3 for v in con):return False
    if sum(map(len,mods+con))!=len(ts):return False
    ms=[vertices(v) for v in mods]
    cs=[vertices(v) for v in con]
    if any(u&v for u,v in combinations(cs,2)):return False
    contacts={}
    graph={i:set() for i in range(len(ms))}
    for piece,c in zip(con,cs):
        hits=[(i,v&c) for i,v in enumerate(ms) if v&c]
        if len(hits)!=2:return False
        (i,e),(j,f)=hits
        if len(e)!=2 or len(f)!=2 or len(e&f)!=1:return False
        if any(not any(pair<=set(t) for t in obj) for mod,pair in ((mods[i],e),(mods[j],f)) for obj in (mod,piece)):
            return False
        q,=e&f
        if q not in flats or (i,j) in contacts:return False
        contacts[i,j]={q}
        graph[i].add(j);graph[j].add(i)
    return (connected(graph) and flats==set().union(*contacts.values()) and
            all(ms[i]&ms[j]==contacts.get((i,j),set()) for i,j in combinations(graph,2)))

def main():
    data=literals()
    dec=from_walls([data['DECAGON']])
    posts={(x,y) for x,y in vertices(dec) if (x%2 or y%2) and
           sum((x,y) in t for t in dec)==(4 if (x+y)%2 else 8)}
    assert certify(dec,posts)[:5]==({(0,0),(2,0)},10,10,0,set()) and len(posts)==11
    try:certify(dec,posts-{(1,0)})
    except AssertionError:pass
    else:raise AssertionError('accepted open direct sightline')
    print('decagon posts',sorted(posts))
    for rows,expected in [
        ([(-3,-2,11),(-3,0,11),(-2,-3,7),(-2,-1,7),(-2,1,13),(-1,-2,13),(-1,0,14),(0,-1,14)],(21,21)),
        ([(-1,0,13),(0,-1,11),(0,1,14),(1,0,7),(1,2,11),(2,1,7)],(17,16))]:
        s,n,l,h,p,f=certify(masks(rows))
        assert (len(s),n,l,h)==(1,*expected,1)
    for ts,base,pinch in [(from_walls(data['PINCH']),22,{(2,0)}),(from_walls(data['HOLE']),26,set()),(square(),48,set())]:
        m=4 if base==48 else 2
        for j in range(9):
            s,n,l,h,p,f=certify(ts)
            assert (len(s),n,l,h,p)==(m+j,base+12*j,base+12*j-bool(pinch),1,pinch)
            if base==48:assert is_assembly(ts,s,f)
            q=(-2-4*j,0); a=(-4-4*j,0)
            graft=module(a,(0,0,1,1))|connector(q,(0,-1),(1,0))
            assert vertices(graft)&vertices(ts)=={q,add(q,(1,-1))}
            ts=ts|graft
    checked=Counter()
    for path in sys.argv[1:]:
        for row in Path(path).read_text().splitlines():
            if not row.startswith(('EQ ','ROOM ')):continue
            ts=set()
            for item in row.split()[1:]:
                x,y,m=map(int,item.split(','))
                ts.update(sector((2*x,2*y),i) for i in range(8) if m>>i&1)
            s,n,_,_,_,f=certify(ts)
            assert is_assembly(ts,s,f)==(n==12*len(s))
            checked[len(s),n==12*len(s)]+=1
    print('small-room decomposition',checked)
if __name__=='__main__':main()
