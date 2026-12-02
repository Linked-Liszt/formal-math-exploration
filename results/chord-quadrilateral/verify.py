"""Exact checks of chord enclosure areas. Standard-library Python 3, under 100 MB.

Default: enumerate all triples and quadruples for the reported maximizers.
--grid: also certify the maxima over the 5-by-5 point grid.
"""
import argparse
from fractions import Fraction
from functools import cmp_to_key
from itertools import combinations, product
from math import gcd


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def cycle(items):
    return zip(items, items[1:] + items[:1])


def turn(a, b, v):
    return det((b[0] - a[0], b[1] - a[1]), (v[0] - a[0], v[1] - a[1]))


def normal(a, b):
    x, y = b[1] - a[1], a[0] - b[0]
    g = gcd(x, y)
    return x // g, y // g


def half(a):
    return a[1] < 0 or (a[1] == 0 and a[0] < 0)


def compare(a, b):
    if half(a) != half(b):
        return 1 if half(a) else -1
    d = det(a, b)
    return (d < 0) - (d > 0)


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def all_normals(p):
    normals = set()
    for a, b in combinations(p, 2):
        x, y = normal(a, b)
        normals.update(((x, y), (-x, -y)))
    return normals


def ratios(p, normals):
    area2 = sum(det(a, b) for a, b in cycle(p))
    normals = sorted(normals, key=cmp_to_key(compare))
    level = [max(dot(u, v) for v in p) for u in normals]
    # Homogeneous vertices (X,Y,W), with W>0 for a forward turn < pi.
    meet = {}
    indices = range(len(normals))
    for i in indices:
        a, b = normals[i]
        for j in indices:
            c, d = normals[j]
            w = a * d - b * c
            if w > 0:
                meet[i, j] = (level[i]*d - b*level[j], a*level[j] - level[i]*c, w)
    for k in (3, 4):
        for ids in combinations(indices, k):
            pairs = list(cycle(ids))
            if any(pair not in meet for pair in pairs):
                continue
            vertices = [meet[pair] for pair in pairs]
            for x, y, w in vertices:
                if any(dot(normals[i], (x, y)) > level[i]*w for i in ids):
                    raise AssertionError("infeasible consecutive support intersection")
            a2 = sum(Fraction(det(a, b), a[2]*b[2]) for a, b in cycle(vertices))
            yield a2 / area2


def minimum(p):
    assert len(set(p)) == len(p)
    for a, b in cycle(p):
        assert all(turn(a, b, v) > 0 for v in p if v != a and v != b)
    normals = all_normals(p)
    best = None
    count = 0
    for ratio in ratios(p, normals):
        count += 1
        if best is None or ratio < best:
            best = ratio
    return best, len(normals) // 2, count


def hull(sorted_points):
    def chain(points):
        h = []
        for a in points:
            while len(h) >= 2 and turn(h[-2], h[-1], a) <= 0:
                h.pop()
            h.append(a)
        return h
    return chain(sorted_points)[:-1] + chain(reversed(sorted_points))[:-1]


def has_enclosure(p, limit):
    # Early exit only with an actual qualifying enclosure.
    edges = {normal(a, b) for a, b in cycle(p)}
    widths = {}
    for u in edges:
        values = [dot(u, v) for v in p]
        widths[u] = max(values) - min(values)
    area2 = sum(det(a, b) for a, b in cycle(p))
    for u, v in combinations(edges, 2):
        if (2 * widths[u] * widths[v] * limit.denominator
                <= limit.numerator * area2 * abs(det(u, v))):
            return True
    for normals in (edges, all_normals(p)):
        if any(r <= limit for r in ratios(p, normals)):
            return True
    return False


GRID = {
    6: ([(0,0),(1,0),(2,1),(2,2),(1,2),(0,1)], Fraction(4,3), 8760),
    7: ([(0,1),(1,0),(2,0),(4,1),(4,3),(2,4),(0,3)], Fraction(32,25), 2772),
    8: ([(0,1),(1,0),(2,0),(4,1),(4,3),(3,4),(1,4),(0,2)], Fraction(16,13), 331),
}

BEST = {
    6: [(10000000,0),(3090170,9510565),(-8090170,5877853),(-8090171,-176156),
        (-8090170,-5877853),(3090170,-9510565)],
    7: [(10000000,-1),(9999999,1),(3090170,9510565),(-8090169,5877853),
        (-8090170,5877852),(-8090170,-5877853),(3090170,-9510565)],
    8: [(9999999,-1),(10000000,1),(3090170,9510565),(-8090169,5877853),
        (-8090170,5877850),(-8090170,-5877852),(-8090169,-5877853),(3090170,-9510565)],
}


# Highest-scoring polygon at each imposed lower bound on relative ear area.
FLOORS = {
    (6, 100): [
        (8755520, -1593912), (10062753, 759373), (3058905, 9403576),
        (-8077196, 5869525), (-8273990, -5636116), (2751175, -8845941),
    ],
    (6, 1000): [
        (8189066, 964449), (6665628, 2699503), (191475, 9750702),
        (-10400089, 5641637), (-8984781, -5677958), (2476356, -8520835),
    ],
    (6, 10000): [
        (10000266, -578), (3091264, 9508289), (-8091428, 5874736),
        (-8089998, -5878536), (3087771, -9514122), (4023915, -8232726),
    ],
    (7, 100): [
        (10633316, 1136636), (3298790, 10182821), (-1985414, 8589572),
        (-8311056, 5681870), (-8171612, -6824717), (3253758, -9616399),
        (9465830, -1318508),
    ],
    (7, 1000): [
        (10869916, 51656), (3463546, 9442143), (-8252747, 5677437),
        (-8286074, 4475032), (-8128226, -6224839), (3649853, -9691645),
        (9727972, -1570276),
    ],
    (7, 10000): [
        (10034220, -25373), (3062128, 9469272), (-8153521, 5869520),
        (-8129592, -1552668), (-8109312, -5852465), (3131537, -9500381),
        (6709608, -4595849),
    ],
    (8, 100): [
        (-601067, 7635807), (-2593653, 6978359), (-9898256, 2527049),
        (-9144512, -1212019), (-6749545, -7648713), (4474085, -8948660),
        (6483936, -4479195), (7831167, 538408),
    ],
    (8, 1000): [
        (9753212, 130175), (6142740, 5621311), (3025832, 10224289),
        (-3279997, 7958149), (-7861885, 6231981), (-7874062, -6305578),
        (2970732, -10085493), (7143181, -3874175),
    ],
    (8, 10000): [
        (8809273, 1723083), (9457358, 3648846), (8233649, 4384711),
        (1019666, 8675699), (-8322448, 90383), (-5689124, -10328315),
        (-1253753, -9468521), (5295376, -8132816),
    ],
}


def check_grid():
    for n, (_, maximum, expected) in GRID.items():
        count = 0
        for subset in combinations(product(range(5), repeat=2), n):
            p = hull(subset)
            if len(p) == n:
                count += 1
                assert has_enclosure(p, maximum), p
        assert count == expected
        print(f'{count} convex {n}-gons checked, maximum {maximum}', flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--grid', action='store_true')
    parser.add_argument('--floors', action='store_true',
                        help='also check the nine relative-ear-floor examples')
    args = parser.parse_args()
    reference = [(0,5),(-5,1),(-3,-4),(3,-4),(5,2)]
    assert minimum(reference)[0] == Fraction(1854,1435)
    for n, (grid_best, expected, _) in GRID.items():
        assert minimum(grid_best)[0] == expected
        r, directions, count = minimum(BEST[n])
        assert 5*r*r < 9
        print(f'n={n}, {directions} directions, {count} bounded tuples, '
              f'ratio {r} = {float(r):.15f}', flush=True)
    if args.floors:
        for (n, den), p in FLOORS.items():
            area2 = sum(det(a, b) for a, b in cycle(p))
            assert all(den * turn(p[i-1], p[i], p[(i+1) % n]) >= area2 for i in range(n))
            r, _, _ = minimum(p)
            assert 5*r*r < 9
            print(f'n={n}, ear floor 1/{den}, ratio {r} = {float(r):.15f}', flush=True)
    if args.grid:
        check_grid()
