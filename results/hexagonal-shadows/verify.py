"""Exact checks, standard Python, normally under one second and 50 MB."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd
from time import monotonic


def sub(a, b):
    return tuple(i-j for i, j in zip(a, b))


def dot(a, b):
    return sum(i*j for i, j in zip(a, b))


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return y*w-z*v, z*u-x*w, x*v-y*u


def primitive(a):
    g = gcd(*a)
    return tuple(t//g for t in a)


def canon(a):
    return a if next(t for t in a if t) > 0 else tuple(-t for t in a)


def supporting_planes(points):
    faces = {}
    for a, b, c in combinations(points, 3):
        n = cross(sub(b, a), sub(c, a))
        if not any(n):
            continue
        d = [dot(n, sub(p, a)) for p in points]
        if max(d) > 0:
            n = tuple(-t for t in n)
            d = [-t for t in d]
        if max(d) == 0:
            faces[primitive(n)] = {i for i, t in enumerate(d) if t == 0}
    return faces


def hull(points):
    planes = supporting_planes(points)
    keep = []
    for i, p in enumerate(points):
        ns = [n for n, ids in planes.items() if i in ids]
        if any(dot(a, cross(b, c)) for a, b, c in combinations(ns, 3)):
            keep.append(p)
    faces = supporting_planes(keep)
    cycles = []
    for n, ids in sorted(faces.items()):
        adj = defaultdict(list)
        for other, js in faces.items():
            common = ids & js
            if n != other and len(common) == 2:
                i, j = common
                adj[i].append(j)
                adj[j].append(i)
        i = min(ids)
        path = [i, min(adj[i])]
        while len(path) < len(ids):
            prev, last = path[-2:]
            path.append(next(j for j in adj[last] if j != prev))
        assert set(path) == ids and path[0] in adj[path[-1]]
        a, b, c = (keep[j] for j in path[:3])
        if dot(n, cross(sub(b, a), sub(c, a))) < 0:
            path = path[:1] + path[:0:-1]
        cycles.append((n, path))
    return keep, cycles


def data(points):
    vs, faces = hull(points)
    edges = defaultdict(list)
    oriented = defaultdict(list)
    for f, (n, path) in enumerate(faces):
        for a, b in zip(path, path[1:]+path[:1]):
            e = tuple(sorted([a, b]))
            edges[e].append(f)
            t = primitive(sub(vs[b], vs[a]))
            oriented[canon(n), t].append((f, a, b))
    assert all(len(fs) == 2 for fs in edges.values())
    directions = defaultdict(list)
    for a, b in edges:
        directions[canon(primitive(sub(vs[b], vs[a])))].append((a, b))
    pairs = []
    for (n, t), flags in list(oriented.items()):
        if t == canon(t):
            opposite = oriented[n, tuple(-x for x in t)]
            pairs.extend(zip(flags, opposite))
    balanced = len(pairs) == len(edges)
    return vs, faces, edges, directions, pairs, balanced


def samples(values):
    values = sorted(set(values))
    if not values:
        return [0]
    return [values[0]-1, *((a+b)/2 for a, b in zip(values, values[1:])), values[-1]+1]


def views(normals):
    # Chart (1,y,z). Sweep slabs between all line intersections and verticals.
    breaks, lines = [], []
    for a, b, c in normals:
        if c:
            lines.append((Fraction(-b, c), Fraction(-a, c)))
        elif b:
            breaks.append(Fraction(-a, b))
    for (m, q), (s, t) in combinations(lines, 2):
        if m != s:
            breaks.append((t-q)/(m-s))
    for y in samples(breaks):
        for z in samples(m*y+q for m, q in lines):
            yield 1, y, z


def shadow_size(points, d):
    # Projection along d to the yz plane, affinely equivalent to the shadow.
    xy = sorted({(y-d[1]*x, z-d[2]*x) for x, y, z in points})
    def chain(pts):
        path = []
        for p in pts:
            while len(path) >= 2:
                a, b = sub(path[-1], path[-2]), sub(p, path[-2])
                if a[0]*b[1] > a[1]*b[0]:
                    break
                path.pop()
            path.append(p)
        return len(path)-1
    return chain(xy)+chain(reversed(xy))


def triangles(kind):
    a = [(0, 0), (1, 1), (0, 2)]
    b = {'aligned': a, 'opposed': [(0, 0), (-1, 1), (0, 2)],
         'tied': [(0, 0), (1, 0), (0, 2)]}[kind]
    return [(s+t, y, z) for (s, y), (t, z) in product(a, b)]


def prism(base):
    return [(x, y, z) for z in (0, 1) for x, y in base]


def check(name, points, expected, vector=None):
    vs, faces, edges, dirs, pairs, ok = data(points)
    ns = [n for n, _ in faces]
    sizes = set()
    for d in views(ns):
        signs = [dot(n, d) for n in ns]
        assert all(signs)
        size = shadow_size(vs, d)
        assert size == sum(signs[i]*signs[j] < 0 for i, j in edges.values())
        sizes.add(size)
    assert sizes == expected and ok == (len(expected) == 1)
    fvec = len(vs), len(edges), len(faces)
    if vector:
        assert fvec == vector
    print(name, fvec, 'shadow sizes', sorted(sizes))
    if name in ('aligned', 'tied'):
        print('vertices', vs, '\nfaces', faces, '\ndirections', dict(dirs), '\npairs', pairs)


if __name__ == '__main__':
    start = monotonic()
    check('aligned', triangles('aligned'), {6}, (9, 16, 9))
    check('opposed', triangles('opposed'), {6}, (8, 14, 8))
    check('tied', triangles('tied'), {6}, (8, 13, 7))
    for base in ([(0, 0), (2, 0), (0, 1)], [(0, 0), (1, 0), (1, 1), (0, 1)],
                 [(0, 0), (3, 0), (2, 2), (0, 1)], [(0, 0), (2, 0), (3, 1), (2, 2), (0, 2)]):
        check('prism', prism(base), {len(base)+2})
    belt = [(x, y, 0) for x, y in product((-1, 1), repeat=2)]
    check('J26 face lattice', belt+[(x, 0, 1) for x in (-1, 1)]+[(0, y, -1) for y in (-1, 1)], {6})
    # Both triangles now have an edge along the intersection of their planes.
    check('shared edge direction', [(s+t, y, z) for s,y in [(0,0),(1,0),(0,2)]
                                    for t,z in [(0,0),(1,0),(0,2)]], {5,6})
    check('tetrahedron', [(0,0,0), (1,0,0), (0,1,0), (0,0,1)], {3,4})
    print(f'{monotonic()-start:.3f} seconds')
