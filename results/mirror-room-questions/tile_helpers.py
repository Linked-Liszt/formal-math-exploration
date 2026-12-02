"""Tile and straight-snake helpers reused from mirror-room-four-sources/verify.py."""
from collections import defaultdict
from itertools import combinations, product

DIR = ((1, 0), (0, 1), (-1, 0), (0, -1))


def add(p, d):
    return p[0] + d[0], p[1] + d[1]


def edge(p, q):
    return tuple(sorted((p, q)))


def connected(vertices, edges):
    todo = [next(iter(vertices))]
    seen = set(todo)
    adj = defaultdict(set)
    for p, q in edges:
        adj[p].add(q)
        adj[q].add(p)
    while todo:
        for q in adj[todo.pop()] - seen:
            seen.add(q)
            todo.append(q)
    return seen == set(vertices)


def snake(n):
    d = 4*(n-1)
    path = [(-2,0),(-1,1),(0,1),(0,2),(1,1),(2,1),(2,2),(3,1),(4,2)]
    for k in range(2, 2*n-2):
        path.extend([(2*k,1),(2*k+1,1),(2*k+2,2)])
    path.extend([(d,1),(d+1,1),(d+2,0),(d+1,0),(d+1,-1),(d,-2),(d,-1)])
    for c in range(d-4, 0, -4):
        path.extend([(c+3,-1),(c+3,0),(c+1,0),(c+1,-1),(c,-2),(c,-1)])
    return path + [(3,-1),(3,0),(1,0),(1,-1),(0,-1),(0,-2),(-1,-1),(-1,0)]


def cross(a, b, p):
    return (b[0]-a[0])*(p[1]-a[1]) - (b[1]-a[1])*(p[0]-a[0])


def inside(triangle, polygon):
    # Ray crossing at the triangle centroid, all coordinates scaled by 3.
    x, y = map(sum, zip(*triangle))
    hits = 0
    for a, b in zip(polygon, polygon[1:] + polygon[:1]):
        if (3*a[1] > y) != (3*b[1] > y):
            det = (b[0]-a[0])*(y-3*a[1]) - (b[1]-a[1])*(x-3*a[0])
            hits += (det > 0) == (b[1] > a[1])
    return hits % 2


def snake_tiles(n):
    polygon = snake(n)
    tiles = []
    for x, y in product(range(-2, 4*(n-1)+2), range(-2, 2)):
        a,b,c,d = (x,y),(x+1,y),(x+1,y+1),(x,y+1)
        for t in ([(a,b,c),(a,c,d)] if (x+y)%2 == 0 else [(a,b,d),(b,c,d)]):
            if inside(t, polygon):
                tiles.append(t)
    return tiles


def inspect(tiles):
    incidence = defaultdict(list)
    for i, t in enumerate(tiles):
        for a, b in combinations(t, 2):
            incidence[edge(a,b)].append(i)
    adjacent = [v for v in incidence.values() if len(v) == 2]
    assert connected(range(len(tiles)), adjacent)
    border = [e for e,v in incidence.items() if len(v)==1]
    nbr = defaultdict(list)
    for a,b in border:
        nbr[a].append(b)
        nbr[b].append(a)
        dx,dy = b[0]-a[0],b[1]-a[1]
        # Exactly the four line families whose reflections preserve both lattices.
        assert dx==0 or dy==0 or (abs(dx)==abs(dy) and (a[0]+a[1])%2==0)
    assert all(len(ns)==2 for ns in nbr.values()) and connected(nbr, border)
    interior = {v for t in tiles for v in t} - nbr.keys()
    flats = {a for a,(b,c) in nbr.items() if cross(b,a,c)==0}
    assert all(x%2==y%2==0 for x,y in interior | flats)
    return interior, len(nbr)-len(flats), len(flats)


