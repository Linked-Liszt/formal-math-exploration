"""Exact component exclusions and upper witnesses. Python 3, standard library.

Component coordinates are A-lattice units. Snake checks use original tile units.
The largest search has two non-source edges per component. No scratch space.
"""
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


def component_shapes(r):
    # Every tree on <=3 sites is an isolated point, edge, or two-edge path.
    o, e = (0, 0), (1, 0)
    shapes = [[(o,)], [(o, e)], [(o, e, (2, 0)), (o, e, (1, 1))]]
    return shapes[r]


def fan_options():
    # Eight cyclic sectors. AC spoke i borders sectors 2*i-1 and 2*i.
    # 0 can only face 0 or 1 at the opposite A. A single can be unmatched
    # (singleton C) or receive an arrow. A pair must send an arrow.
    options = set()
    for start, length in product(range(8), range(1, 8)):
        sectors = {(start + j) % 8 for j in range(length)}
        counts = [int((2*i-1) % 8 in sectors) + int(2*i in sectors)
                  for i in range(4)]
        choices = [((0, 1) if k == 1 else (2,) if k == 2 else (0,))
                   for k in counts]
        options.update(product(*choices))
    return options


FANS = fan_options()


def component_census(r):
    trials = survivors = peak = 0
    for path in component_shapes(r):
        sites = set(path)
        border = sorted({add(p, d) for p in sites for d in DIR} - sites)
        for bits in product((False, True), repeat=r):
            arrows = {(b, a) if rev else (a, b)
                      for a, b, rev in zip(path, path[1:], bits)}
            for k in range(len(border) + 1):
                for sources in combinations(border, k):
                    trials += 1
                    forced = set(arrows)
                    for s in sources:
                        forced.update((s, add(s, d)) for d in DIR)
                    edges = {edge(p, q) for p, q in forced}
                    vertices = sites | {v for e in edges for v in e}
                    # Connected by construction. Duplicate opposing arrows
                    # violate the C condition. A cycle contradicts hole-freeness.
                    if len(edges) != len(forced) or len(edges) != len(vertices)-1:
                        continue
                    assert connected(vertices, edges)
                    for p in sites:
                        profile = tuple(2 if (p, add(p, d)) in forced else
                                        1 if (add(p, d), p) in forced else 0
                                        for d in DIR)
                        if profile not in FANS:
                            break
                    else:
                        peak = max(k, peak)
                        survivors += 1
    return trials, survivors, peak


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


def main():
    for n in (2, 3, 4):
        side_cap = 12*n-1
        slack = side_cap-(10*n+2)
        flat_cap = slack//2
        tile_cap = side_cap+2*n-2+flat_cap
        results = [component_census(r) for r in range(flat_cap+1)]
        print(f'M={n} N<={side_cap} T<={tile_cap} component rows '
              f'(trials,survivors,max attachments)={results}')
        # Summing k-1 over components gives n-1. Each is <=r.
        assert all(peak<=r+1 for r,(_,_,peak) in enumerate(results))
        assert flat_cap < n-1
        tiles = snake_tiles(n)
        sources, sides, flats = inspect(tiles)
        assert sources == {(4*j,0) for j in range(n)}
        assert (len(tiles), sides, flats)==(15*n-3,12*n,n-1)
        print(f'upper: T={len(tiles)} N={sides} sources={sorted(sources)}')
    # Removing an interior tile must break a geometric check or the expected
    # source and side counts.
    tiles = snake_tiles(2)
    i = next(i for i,t in enumerate(tiles) if (0,0) in t)
    try:
        sources, sides, _ = inspect(tiles[:i] + tiles[i+1:])
        assert sources == {(0,0),(4,0)} and sides == 24
    except AssertionError:
        pass
    else:
        raise AssertionError('accepted damaged snake')


if __name__ == '__main__':
    main()
