"""Exact checks, standard library only. Small polynomial arrays, under 32 MB.

Coefficients are in ascending order. For fixed counts we retain a common
denominator (1+t)^r and also report the reduced fraction for each dilate.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product, zip_longest
from math import gcd, lcm, prod
from time import perf_counter


def trim(poly):
    poly = list(poly)
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def mul(left, right):
    out = [0] * (len(left) + len(right))
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            out[i + j] += x * y
    return trim(out)


def power(poly, exponent):
    out = [1]
    for _ in range(exponent):
        out = mul(out, poly)
    return out


def numerators(count, p, q, m):
    # Ordinary h* has degree < p+q. The fixed quasipolynomial has
    # period dividing two and degree <= p-1 on each parity class.
    # Thus H=(1-t^2)^p F has degree < 2p (p-th differences).
    limit = 2 * (p + q) + 2
    total, fixed = zip(*(count(m * k) for k in range(limit)))
    a = mul(total, power([1, -1], p + q))[:limit]
    h = mul(fixed, power([1, 0, -1], p))[:limit]
    assert not any(a[p + q:]) and not any(h[2 * p:])
    r = max(0, p - q)
    top = mul(trim(h), power([1, 1], max(0, q - p)))
    return trim(a), top, r


def reduced(top, r):
    while r and sum((-1)**i * x for i, x in enumerate(top)) == 0:
        quot = []
        last = 0
        for c in top:
            last = c - last
            quot.append(last)
        assert quot.pop() == 0
        top = quot
        r -= 1
    return top, r


def effective(a, top, r):
    b, r = reduced(top, r)
    if r:
        return False
    size = max(len(a), len(b))
    a = a + [0] * (size - len(a))
    b = b + [0] * (size - len(b))
    assert all((x - y) % 2 == 0 for x, y in zip(a, b))
    return all(x >= abs(y) for x, y in zip(a, b))


def comparison(a, top, r):
    left = mul(a, power([1, 1], r))
    return all(x >= y for x, y in zip_longest(left, top, fillvalue=0))


def box_search():
    # Linear part: trivial axes, sign axes, and pairs interchanged.
    # Each sign axis acts by x -> side - x in a box based at the origin.
    stats = Counter()
    for n in (2, 3, 4):
        for swaps in range(n // 2 + 1):
            singles = n - 2 * swaps
            for flips in range(singles + 1):
                q = flips + swaps
                if not q:
                    continue
                p = n + 1 - q
                for sides in product(range(1, 4), repeat=singles + swaps):
                    def count(k):
                        ends = [k * side for side in sides]
                        total = prod(x + 1 for x in ends) * prod(x + 1 for x in ends[singles:])
                        fixed = prod(x + 1 for x in ends[flips:]) * all(x % 2 == 0 for x in ends[:flips])
                        return total, fixed

                    a, top, r = numerators(count, p, q, 1)
                    assert comparison(a, top, r)
                    kind = 'pole' if reduced(top, r)[1] else 'polynomial'
                    stats[n, kind] += 1
    print('A, labelled boxes', sorted(stats.items()))


def pyramid_search():
    # conv(0, (1,0,0),(0,1,0),(1,0,h),(0,1,h)), swapping x,y.
    # At x+y=s, 0<=z<=h*s. Extra interval has trivial action.
    for height in range(1, 5):
        for extra in range(4):  # zero means omit the extra interval
            def count(k):
                length = extra * k + 1
                return (length * sum((s+1)*(height*s+1) for s in range(k+1)),
                        length * sum(height*s+1 for s in range(0,k+1,2)))

            p = 3 + int(extra > 0)
            a, top, r = numerators(count, p, 1, 1)
            assert reduced(top, r)[1] and comparison(a, top, r)
    print('A, 16 swap pyramids and prisms, all with poles')


def cross(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def hull(points):
    def chain(xs):
        out = []
        for pt in xs:
            while len(out) >= 2 and cross(out[-2], out[-1], pt) <= 0:
                out.pop()
            out.append(pt)
        return out[:-1]

    xs = sorted(points)
    return tuple(chain(xs) + chain(reversed(xs)))


def polygon_search():
    # Use coordinates doubled in BOTH directions, relative to fixed lattice Z^2.
    # Test c1 equality via N(4)-N(2) and N(3)-N(1), subtracting area.
    grid = list(product(range(5), (0, 2, 4)))
    polygons = {hull(pts) for r in (3, 4) for pts in combinations(grid, r)}
    stats = Counter()
    for vertices in polygons:
        if len(vertices) < 3:
            continue
        edges = list(zip(vertices, vertices[1:] + vertices[:1]))
        bad_edge = False
        twice_doubled_area = 0
        constraints = []
        for (x, y), (u, v) in edges:
            dx, dy = u-x, v-y
            g = gcd(dx, dy)
            nx, ny = dy//g, -dx//g
            h = nx*x + ny*y
            bad_edge |= bool(h % 2)
            constraints.append((nx, ny, h))
            twice_doubled_area += x*v - u*y
        area = Fraction(twice_doubled_area, 8)
        def count(k):
            return sum(all(2*(nx*x+ny*y) <= k*h for nx,ny,h in constraints)
                       for x,y in product(range(2*k+1), repeat=2))
        even = (count(4)-count(2)-12*area)/2
        odd = (count(3)-count(1)-8*area)/2
        assert (even > odd) == bad_edge and (even == odd) == (not bad_edge)
        stats[bad_edge] += 1
    print('B, fixed polygons by presence of half-integral support', sorted(stats.items()))


ORBIT_REPS = [(1,0,0,0,0,0), (0,0,1,0,0,0), (0,1,0,1,1,0), (0,0,1,1,1,0)]


def inverse(matrix):
    n = len(matrix)
    rows = [[Fraction(a) for a in row] + [Fraction(i == j) for j in range(n)]
            for i, row in enumerate(matrix)]
    for j in range(n):
        pivot = next((i for i in range(j,n) if rows[i][j]), None)
        if pivot is None:
            return None
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [a/rows[j][j] for a in rows[j]]
        for i in range(n):
            if i != j:
                c = rows[i][j]
                rows[i] = [a-c*b for a,b in zip(rows[i],rows[j])]
    # Each row tests only a sign, so clear its positive denominator.
    out = []
    for row in rows:
        denom = lcm(*(a.denominator for a in row[n:]))
        out.append([int(a*denom) for a in row[n:]])
    return out


def direct_count():
    vertices = ORBIT_REPS + [v[3:]+v[:3] for v in ORBIT_REPS]
    cones = []
    for simplex in combinations(vertices, 7):
        inv = inverse(list(zip(*(v+(1,) for v in simplex))))
        if inv is not None:
            cones.append(inv)
    assert cones
    # Caratheodory: the full simplices on the given points cover the hull.
    # a has degree <= 6; H has degree <= 7. At k=7 only fixed points
    # are needed. At k<=6 enumerate the entire bounding box.
    for k in range(8):
        total = fixed = 0
        points = product(range(k+1), repeat=6) if k < 7 else (
            u + u for u in product(range(k+1), repeat=3))
        for x in points:
            point = x + (k,)
            if any(all(sum(a*b for a,b in zip(row,point)) >= 0 for row in cone)
                   for cone in cones):
                total += 1
                fixed += x[:3] == x[3:]
        expected_total, expected_fixed = example56(k)
        assert fixed == expected_fixed
        if k < 7:
            assert total == expected_total


@cache
def example56(k):
    total = fixed = 0
    for a in range(k+1):
        for b in range(k-a+1):
            c = k-a-b
            total += (a+1)**2*(b+1)*(c+1) + a*a*b*c
            if a%2 == b%2 == c%2:
                fixed += a if a%2 else a+1
    return total, fixed


def odd_dilates():
    direct_count()
    a, b = [1,1,0,1,1], [1,-1,2,-1,1]
    for m in (1,3,5,7,9):
        am, top, r = numerators(example56, 4, 3, m)
        bm, den = reduced(top, r)
        assert den == 0 and effective(am, top, r) == (m > 1)
        assert comparison(am, top, r)
        s = [1]*m
        signed = [(-1)**j for j in range(m)]
        assert am == trim(mul(a, power(s,7))[::m])
        assert bm == trim(mul(mul(b,power(s,4)), power(signed,3))[::m])
        print(f'C, m={m}: a={am}, b={bm}')
    for i in range(5):
        for j in range(i+1,6):
            if (i,j) != (2,3):
                assert abs(sum(b[i:j])) <= sum(a[i:j])


if __name__ == '__main__':
    start = perf_counter()
    box_search()
    pyramid_search()
    polygon_search()
    odd_dilates()
    print(f'Passed in {perf_counter()-start:.2f} seconds')
