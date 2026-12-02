"""Appendix B.1 as a boundary walk. Flood across unblocked triangle edges."""
from collections import defaultdict
from itertools import combinations, product
from math import gcd

def add(a,b):
    return tuple(x+y for x,y in zip(a,b))

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def det(a,b):
    return a[0]*b[1]-a[1]*b[0]

def edge(a,b):
    return tuple(sorted((a,b)))

E,N,W,S=(1,0),(0,1),(-1,0),(0,-1)
NE,SE,SW,NW=(1,1),(1,-1),(-1,-1),(-1,1)
def snake(n):
    upper=[NE,E,N,SE,E,N,SE,NE]+[S,E,NE]*(2*n-4)+[S,E,SE]
    lower=[W,S,SW,N]+[W,N,(-2,0),S,SW,N]*(n-2)+[W,N,(-2,0),S,W,S,NW,N,W]
    path=[(-2,0)]
    for v in upper+lower:path.append(add(path[-1],v))
    assert path[0]==path[-1]
    return path[:-1]

def mirror(a,b):
    # Compute the actual affine reflection from its projection formula.
    u=sub(b,a)
    norm=sum(v*v for v in u)
    def reflect(p):
        offset=sub(p,a)
        coeff=2*sum(i*j for i,j in zip(offset,u))
        numer=[coeff*v for v in u]
        assert all(z%norm==0 for z in numer)
        return add(a,sub([z//norm for z in numer],offset))
    t=reflect((0,0))
    cols=[sub(reflect(e),t) for e in (E,N)]
    assert abs(det(*cols))==1 and not any(k%2 for k in t)
    # An integral linear part of determinant +/-1 and even translation
    # preserve both lattices in both directions.

def inspect(path, auditor=None):
    border={}
    for a,b in zip(path,path[1:]+path[:1]):
        mirror(a,b)
        dx,dy=sub(b,a)
        g=gcd(dx,dy)
        assert g>0
        u=(dx//g,dy//g)
        for _ in range(g):
            assert a not in border
            border[a]=u
            a=add(a,u)
    walls={edge(p,add(p,u)) for p,u in border.items()}
    interior_seed=sub(path[1],path[0])
    incident=defaultdict(list)
    for x,y in product(*(range(min(c)-1,max(c)+1) for c in zip(*path))):
        box=[(x,y),(x+1,y),(x+1,y+1),(x,y+1)]
        a,b=sorted((p for p in box if sum(p)%2==0))
        for c in box:
            if c in (a,b):continue
            tri=(a,b,c)
            for i,j in combinations(tri,2):incident[edge(i,j)].append(tri)
    a=path[0]
    candidates=incident[edge(a,add(a,border[a]))]
    todo=[t for t in candidates if any(det(interior_seed,sub(v,a))<0 for v in t)]
    assert len(todo)==1
    tiles=set()
    while todo:
        t=todo.pop()
        if t in tiles:continue
        tiles.add(t)
        for i,j in combinations(t,2):
            e=edge(i,j)
            if e not in walls:
                assert len(incident[e])==2
                todo.extend(incident[e])
    actual={e for e,ts in incident.items() if sum(t in tiles for t in ts)==1}
    assert actual==walls
    inside={v for t in tiles for v in t}-border.keys()
    corners={add(v,d) for v,d in border.items() if border[add(v,d)]!=d}
    flat=border.keys()-corners
    # Any lattice point of a unit-area-determinant triangle is a vertex.
    for a,b,c in tiles:assert abs(det(sub(b,a),sub(c,a)))==1
    assert all(x%2==0 and y%2==0 for x,y in inside|flat), 'unabsorbed lattice blocker'
    if auditor:
        import subprocess
        occupancy=defaultdict(int)
        quadrants=[(1,1),(-1,1),(-1,-1),(1,-1)]
        for a,b,c in tiles:
            dx=a[0]+b[0]-2*c[0]
            dy=a[1]+b[1]-2*c[1]
            occupancy[c]|=1<<quadrants.index((dx,dy))
        data=''.join(f'{x} {y} {m}\n' for (x,y),m in occupancy.items())
        proc=subprocess.run([auditor,'--fixture'],input=data,text=True,
                            capture_output=True,check=True)
        assert list(map(int,proc.stdout.split()))==[len(inside),len(corners)]
    return len(tiles),len(corners),len(flat),sorted(inside)

if __name__=='__main__':
    import sys
    auditor=sys.argv[1] if len(sys.argv)>1 else None
    for n in (2,3,4,10,24):
        counts=inspect(snake(n),auditor)
        print(n,counts)
        assert counts==(15*n-3,12*n,n-1,[(4*j,0) for j in range(n)])
    try:
        inspect([(-1,-1),(-1,1),(5,1),(5,-1)])
    except AssertionError as exc:
        assert str(exc)=='unabsorbed lattice blocker'
    else:raise AssertionError('accepted a rectangle with a direct sightline')
    try:mirror((1,0),(2,1))
    except AssertionError:pass
    else:raise AssertionError('accepted parity-changing reflection')
