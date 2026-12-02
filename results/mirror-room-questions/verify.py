"""Exact witness and search checks. Python standard library. Run without -O."""
from collections import defaultdict,Counter
from itertools import combinations,product
from math import gcd
import sys
sys.dont_write_bytecode=True
from assemblies import DIR,add,options,tiles_of,census,realize_graph
from posts import search

import tile_helpers as prior

def from_loops(loops):
    xs,ys=zip(*(p for loop in loops for p in loop))
    tiles=set()
    for x,y in product(range(min(xs),max(xs)),range(min(ys),max(ys))):
        a,b,c,d=(x,y),(x+1,y),(x+1,y+1),(x,y+1)
        for t in ([(a,b,c),(a,c,d)] if (x+y)%2==0 else [(a,b,d),(b,c,d)]):
            if sum(prior.inside(t,l) for l in loops)%2:
                tiles.add(tuple(sorted(t)))
    return tiles

def primitive_edges(loops):
    edges=set()
    for loop in loops:
        for a,b in zip(loop,loop[1:]+loop[:1]):
            dx,dy=b[0]-a[0],b[1]-a[1]
            g=gcd(dx,dy)
            assert g and (not dx or not dy or (abs(dx)==abs(dy) and sum(a)%2==0))
            for _ in range(g):
                q=add(a,(dx//g,dy//g))
                e=prior.edge(a,q)
                assert e not in edges
                edges.add(e)
                a=q
    return edges

def audit_tiles(tiles,pinch=None,posts=frozenset(),loops=None,expected_sources=None):
    incidence=defaultdict(list)
    for i,t in enumerate(tiles):
        a,b,c=sorted(t)
        assert abs(prior.cross(a,b,c))==1
        for p,q in combinations(t,2):
            dx,dy=q[0]-p[0],q[1]-p[1]
            assert max(abs(dx),abs(dy))==1 and (not dx or not dy or sum(p)%2==0)
            incidence[prior.edge(p,q)].append(i)
    assert prior.connected(range(len(tiles)),[v for v in incidence.values() if len(v)==2])
    border={e for e,v in incidence.items() if len(v)==1}
    if loops is not None: assert primitive_edges(loops)==border
    adj=defaultdict(list)
    for a,b in border:
        adj[a].append(b)
        adj[b].append(a)
    points={p for t in tiles for p in t}
    interior=points-adj.keys()
    sources={p for p in interior if all(v%2==0 for v in p)}
    assert interior-sources==set(posts)
    if expected_sources is not None: assert sources==expected_sources
    flats=set()
    for p,ns in adj.items():
        if p==pinch:
            assert len(ns)==4
        else:
            assert len(ns)==2
            if prior.cross(p,*ns)==0:
                assert all(v%2==0 for v in p)
                flats.add(p)
    assert pinch is None or pinch in adj
    # Euler of connected plane tile complex counts bounded complementary faces.
    h=1-len(points)+len(incidence)-len(tiles)
    return len(sources),len(adj)+int(pinch is not None)-len(flats),len(flats),h

DECAGON=[(-2,-1),(-2,1),(-1,1),(1,3),(3,1),(4,1),(4,-1),(3,-1),(1,-3),(-1,-1)]
PINCH=[[(2,0),(3,-1),(3,-2),(4,-2),(3,-3),(2,-3),(2,-4),(1,-3),(1,-2),(0,-2),
        (0,-1),(-1,-1),(-2,0),(-1,0),(-1,1),(0,2),(0,1),(1,1)],
       [(2,0),(1,0),(1,-1),(2,-1)]]
HOLE=[[(-1,0),(-2,0),(-1,-1),(0,-1),(0,-2),(1,-1),(1,0),(2,0),(2,1),(3,1),(4,2),
       (3,2),(3,3),(2,3),(2,4),(1,3),(0,3),(0,4),(-1,3),(-1,2),(-2,2),(-1,1)],
      [(0,1),(0,2),(1,2),(1,1)]]

def graft():
    # One module at (-4,0), and the south-facing connector at (-2,0).
    s=(-4,0)
    out=set()
    def tri(*pts):out.add(tuple(sorted(pts)))
    for d,bit in zip(DIR,(0,0,1,1)):
        c=add(s,d)
        l=(-d[1],d[0]); r=(d[1],-d[0])
        for v in (l,r):tri(s,c,add(c,v))
        tri(c,add(c,d),add(c,l if bit else r))
    q=(-2,0); c=(-2,-1)
    tri(c,q,(-3,-1));tri(c,q,(-1,-1));tri(c,(-2,-2),(-1,-1))
    return out

def holes():
    piece=graft()
    for loops,pinch,initial in ((PINCH,(2,0),22),(HOLE,None,26)):
        base=from_loops(loops)
        assert audit_tiles(base,pinch,loops=loops)[:2]==(2,initial)
        for j in range(7):
            shift=lambda t:tuple((x-4*j,y) for x,y in t)
            new={shift(t) for t in piece}
            assert not base&new
            verts=lambda ts:{p for t in ts for p in t}
            assert verts(base)&verts(new)=={(-2-4*j,0),(-1-4*j,-1)}
            base|=new
            m,s,f,h=audit_tiles(base,pinch)
            assert (m,s,h)==(3+j,initial+12*(j+1),1)
    return True

def notched(n,choices):
    path=prior.snake(n)
    for j,choice in enumerate(choices,1):
        c=4*j
        k=path.index((c,-2))
        assert path[k-1:k+3]==[(c+1,-1),(c,-2),(c,-1),(c-1,-1)]
        replacement=[[(c,-1),(c,0)],[(c,0),(c,-1)],[(c,0)]][choice]
        path[k:k+2]=replacement
    return path

def main():
    assert __debug__
    cases=[(x,y) for x in range(2,8,2) for y in range(0,x+1,2)]
    assert all(search(9,p) is None for p in cases)
    posttiles=from_loops([DECAGON])
    points={p for t in posttiles for p in t}
    border={p for e in primitive_edges([DECAGON]) for p in e}
    sources={(0,0),(2,0)}
    posts=points-border-sources
    assert audit_tiles(posttiles,posts=posts,loops=[DECAGON],expected_sources=sources)[:2]==(2,10)
    try:audit_tiles(posttiles,posts=posts-{min(posts)})
    except AssertionError:pass
    else:raise AssertionError('accepted removed post')
    print('post minimum 10; posts:',sorted(posts))
    for choices in product(range(3),repeat=4):
        path=notched(5,choices)
        assert prior.inspect(from_loops([path]))[:2]==({(0,0)},60-choices.count(2))
    def check_embedding(shape,choice):
        n=len(shape)
        edges=sum(add(p,d) in shape for p in shape for d in DIR)//2
        assert audit_tiles(tiles_of(choice))==(n,12*n,edges,edges-n+1)
    rows=list(census(8,check_embedding))
    assert rows[-1]==(8,369,322,255)
    print('embedding census (n, shapes, accepted, accepted trees)',rows)
    for k in range(8):
        coords=[(0,0),(0,1),(1,0),(1,1)]+[(-j,0) for j in range(1,k+1)]
        cfg=next(options(coords))
        assert audit_tiles(tiles_of(cfg))==(len(coords),12*len(coords),len(coords),1)
    square={(0,0):(0,1,1,1),(0,1):(1,0,1,0),(1,0):(0,0,1,0),(1,1):(0,0,0,1)}
    assert square in options(tuple(square))
    base=tiles_of(square)
    for j in range(8):
        new={tuple((x-4*j,y) for x,y in t) for t in graft()}
        assert not base&new
        assert {p for t in base for p in t}&{p for t in new for p in t}=={(-2-4*j,0),(-1-4*j,-1)}
        base|=new
        assert audit_tiles(base)==(5+j,12*(5+j),5+j,1)
    assert realize_graph({i:{(i-1)%3,(i+1)%3} for i in range(3)}) is None
    assert realize_graph({i:{(i-1)%4,(i+1)%4} for i in range(4)}) is not None
    assert prior.inspect(prior.snake_tiles(2))[:2]==({(0,0),(4,0)},24)
    from tilings import check as other_tilings
    from trapezoids import check as ring_ray
    other_tilings()
    print('multi-hole ray',ring_ray())
    from single import genuine,pinched
    assert genuine(20) is None
    assert audit_tiles(genuine(21))[:2]==(1,21)
    assert pinched(16) is None and pinched(15,True) is None
    assert pinched(17)[2]==17 and pinched(16,True)[2]==16
    from decagons import census as decagon_census
    assert decagon_census()=={(2,11):1}
    assert holes()
    print('snake notches, unicyclic assemblies and hole grafts passed')

if __name__=='__main__':main()
