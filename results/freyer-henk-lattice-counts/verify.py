"""Exact closed polytope counts in 3D, using Python integers and fractions.
Memory: a few MB for the cases in main. No dependencies.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, floor, gcd, lcm, prod


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def cross(u, v):
    x, y, z = u
    a, b, c = v
    return y*c-z*b, z*a-x*c, x*b-y*a


def sub(u, v):
    return tuple(a-b for a, b in zip(u, v))


def facets(vertices):
    """Supporting planes of a full-dimensional rational V-polytope."""
    planes = set()
    for p, q, r in combinations(vertices, 3):
        n = cross(sub(q, p), sub(r, p))
        if not any(n):
            continue
        h = dot(n, p)
        values = [dot(n, v)-h for v in vertices]
        if max(values) > 0 and min(values) < 0:
            continue
        if max(values) == min(values):
            raise ValueError("lower-dimensional input")
        row = (*n, h)
        factor = lcm(*(v.denominator for v in row))
        ints = [int(v*factor) for v in row]
        divisor = gcd(*ints) * (-1 if max(values) > 0 else 1)
        planes.add(tuple(v//divisor for v in ints))
    if not planes:
        raise ValueError("no supporting facets")
    return tuple(sorted(planes))


def intersection(rows):
    normals = [r[:3] for r in rows]
    a, b, c = normals
    columns = cross(b, c), cross(c, a), cross(a, b)
    det = dot(a, columns[0])
    if det:
        values = [r[3] for r in rows]
        return tuple(F(dot(values, axis), det) for axis in zip(*columns))


def vertices_of(rows):
    """Vertices of a bounded full-dimensional rational intersection a.x <= h."""
    vertices = set()
    for triple in combinations(rows, 3):
        p = intersection(triple)
        if p and all(dot(r[:3], p) <= r[3] for r in rows):
            vertices.add(p)
    if not vertices:
        raise ValueError("expected a nonempty bounded 3-polytope")
    return vertices


def box(vertices):
    return tuple((ceil(min(axis)), floor(max(axis))) for axis in zip(*vertices))


def fibers(rows, bounds):
    """Yield nonempty vertical lattice intervals inside the supplied outer box."""
    (xmin, xmax), (ymin, ymax), (zmin, zmax) = bounds
    for x in range(xmin, xmax+1):
        for y in range(ymin, ymax+1):
            low, high = zmin, zmax
            for a, b, c, h in rows:
                s = h-a*x-b*y
                if c > 0:
                    high = min(high, s//c)
                elif c < 0:
                    low = max(low, -(s//-c))
                elif s < 0:
                    break
                if high < low:
                    break
            else:
                if low <= high:
                    yield x, y, low, high


def counts(rows, bounds):
    total = sx = sy = sz = 0
    for x, y, low, high in fibers(rows, bounds):
        size = high-low+1
        total += size
        sx += (x == 0)*size
        sy += (y == 0)*size
        sz += low <= 0 <= high
    return total, (sx, sy, sz)


def brute(rows, bounds):
    return {p for p in product(*(range(a, b+1) for a, b in bounds))
            if all(dot(r[:3], p) <= r[3] for r in rows)}


def check(rows, expected):
    vertices = vertices_of(rows)
    bounds = box(vertices)
    independent = brute(rows, bounds)
    recovered = facets(sorted(vertices))
    points = {(x, y, z) for x, y, a, b in fibers(recovered, bounds)
              for z in range(a, b+1)}
    assert points == independent and len(points) == expected
    return bounds


def signed_slabs(rows):
    return [(*[s*a for a in row[:3]], row[3]) for row in rows for s in (-1, 1)]


def pyramid(h):
    return [(*p, 0) for p in product((-1, 1), repeat=2)] + [(0, 0, h), (0, 0, -h)]


def check_octahedron():
    generators = [(1, 0, -6), (0, 1, -6), (1, 1, 5)]
    vertices = generators + [tuple(-a for a in v) for v in generators]
    rows = facets(vertices)
    for k, expected in ((0, 17), (1, 35)):
        shift = (F(k, 3), F(2*k, 3), 0)
        translated = [tuple(a+b for a, b in zip(v, shift)) for v in vertices]
        bounds = box(translated)
        shifted_rows = [(a,b,c,d+dot((a,b,c),shift)) for a,b,c,d in rows]
        via_facets = {(x,y,z) for x,y,lo,hi in fibers(shifted_rows, bounds)
                      for z in range(lo,hi+1)}
        # Independently invert the generator matrix. Use a larger fixed outer box.
        via_basis = set()
        for x,y,z in product(range(-2,3), range(-2,3), range(-7,8)):
            X, Y = 3*x-k, 3*y-2*k
            C = 3*z+6*X+6*Y
            if abs(17*X-C)+abs(17*Y-C)+abs(C) <= 51:
                via_basis.add((x,y,z))
        assert via_facets == via_basis == brute(shifted_rows,bounds)
        assert len(via_basis) == expected
        print("CNJ-03 shift",shift,"count",expected,"fibers",list(fibers(shifted_rows,bounds)))

    # Unsheared large-height family. Cost is independent of height.
    h = 30000
    v = [(1,0,0),(0,1,0),(1,1,h)]
    v += [tuple(-a for a in p) for p in v]
    rows = facets(v)
    t = (F(1,3), F(2,3), 0)
    n = counts(rows, box(v))[0]
    shifted = [(a,b,c,d+dot((a,b,c),t)) for a,b,c,d in rows]
    m = counts(shifted, box([tuple(a+b for a,b in zip(p,t)) for p in v]))[0]
    assert (n,m) == (20007,60003)
    print("CNJ-03 height",h,"count ratio",F(m,n))


def check_berg():
    # Berg's construction, rho=3, d=3, with separating vector (1,2,4).
    generators = set(product((-1,0,1), repeat=3))
    for p in product((-1,0,1,2), repeat=3):
        if 2 in p and sum(w*x for w,x in zip((1,2,4),p) if x!=2)>0:
            generators.update((p,tuple(-x for x in p)))
    assert len(generators)==57
    rows = facets(sorted(generators))
    assert brute(rows, ((-2,2),)*3) == generators
    half = [(2*a,2*b,2*c,d) for a,b,c,d in rows]
    assert counts(half, ((-1,1),)*3)[0] == 1
    print("CNJ-05 Berg construction: 1 and 57")


def main():
    check_octahedron()
    check_berg()
    for m, expected in [(1, 1), (2, 33)]:
        rows = signed_slabs([(2, 0, 0, m), (-2, 4, 0, 3*m), (0, 0, 2, m)])
        print("CNJ-05 scale", m, "count", expected, "box", check(rows, expected))
    for h in (1, 2, 9, 64, 10000):
        v = pyramid(h)
        rows = facets(v)
        n, sections = counts(rows, box(v))
        assert (n, sections) == (2*h+9, (2*h+3, 2*h+3, 9))
        t = (F(1, 2), F(1, 2), 0)
        shifted = [(a, b, c, floor(d+dot((a,b,c), t))) for a,b,c,d in rows]
        shifted_box = box([tuple(a+b for a,b in zip(p,t)) for p in v])
        k = counts(shifted, shifted_box)[0]
        assert k == 4*(2*(h//2)+1)
        if h <= 9:
            assert len(brute(shifted, shifted_box)) == k
            assert len(brute(rows, box(v))) == n
        print("height", h, "translation", F(k,n), "sections", F(prod(sections),n*n))


def hnf_bases(determinant):
    """Columns of generators with their row matrix in upper row Hermite form."""
    for a in range(1, determinant + 1):
        for b in range(1, determinant//a + 1):
            if determinant % (a*b):
                continue
            c = determinant//(a*b)
            for u,v,w in product(range(b),range(c),range(c)):
                yield ((a,0,0),(u,b,0),(v,w,c))


def coefficient_group(cofactors, determinant):
    """V inverse times Z^3 modulo Z^3, expressed in units of 1/determinant."""
    steps = list(zip(*cofactors))
    zero = (0,0,0)
    seen = {zero}
    queue = [zero]
    while queue:
        p = queue.pop()
        for step in steps:
            q = tuple((x+y)%determinant for x,y in zip(p,step))
            if q not in seen:
                seen.add(q)
                queue.append(q)
    assert len(seen) == determinant
    return tuple(sorted(seen))


def largest_octahedron_translate(cofactors, determinant):
    """Maximum and centered counts, by histograms on intersections of facet planes."""
    from collections import Counter
    signs = ((1,1,1),(-1,1,1),(1,-1,1),(1,1,-1))
    normals, heights = [], []
    for s in signs:
        n = tuple(dot(s, column) for column in zip(*cofactors))
        divisor = gcd(*n)
        normals.append(tuple(x//divisor for x in n))
        heights.append(determinant//divisor)

    maximum, center = 0, None
    for omit in range(4):
        idx = [i for i in range(4) if i!=omit]
        a,b,c = (normals[i] for i in idx)
        columns = cross(b,c),cross(c,a),cross(a,b)
        det = abs(dot(a,columns[0]))
        # For a choice of three integral facet pairings y_i, the fourth
        # inequality is integral after clearing the four support denominators.
        weights = [(1 if i==0 else -1)*(determinant//heights[i]) for i in idx]
        hist = Counter()
        for x in range(-heights[idx[0]], heights[idx[0]]+1):
            for y in range(-heights[idx[1]], heights[idx[1]]+1):
                offset = x*weights[0]+y*weights[1]
                initial = [x*s+y*t for s,t in zip(columns[0],columns[1])]
                for z in range(-heights[idx[2]], heights[idx[2]]+1):
                    if abs(offset+z*weights[2])<=determinant:
                        key = tuple((i+z*j)%det for i,j in zip(initial,columns[2]))
                        hist[key] += 1
        if center is None:
            center = hist[(0,0,0)]
        assert center == hist[(0,0,0)]
        maximum = max(maximum, max(hist.values()))
        if len(set(heights)) == 1:
            break  # The fourth pairing is integral whenever the other three are.
    return maximum, center


def check_minimality():
    from itertools import permutations
    checked = 0
    hits = []
    for d in range(1,18):
        seen = set()
        best = F(0)
        for g in hnf_bases(d):
            a,b,c = g
            co = (cross(b,c),cross(c,a),cross(a,b))
            group = coefficient_group(co,d)
            if group in seen:
                continue
            for order in permutations(range(3)):
                for sy,sz in product((-1,1),repeat=2):
                    seen.add(tuple(sorted((v[order[0]],sy*v[order[1]]%d,sz*v[order[2]]%d)
                                          for v in group)))
            checked += 1
            num,den = largest_octahedron_translate(co,d)
            best = max(best,F(num,den))
            if num > 2*den:
                hits.append((g,num,den))
        print("generator determinant",d,"maximum ratio",best)
    assert checked == 328
    assert hits == [(((1,0,0),(0,1,0),(1,1,17)),35,17)]
    print("Only violating class through determinant 17:", hits[0])


if __name__ == "__main__":
    import sys
    main()
    if sys.argv[1:] == ["--minimality"]:
        check_minimality()
