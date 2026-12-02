"""Exact bounded integer search and unrestricted four-frame real exclusion.
Standard library, streaming; < 10 MB of auxiliary storage.
"""
from bisect import bisect_right
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb


def integer_window(n, T, r):
    edges = [F(1)]
    while edges[-1] <= T:
        edges.append(edges[-1]*r)
    masks = [0] + [1 << (bisect_right(edges, d)-1) for d in range(1, T+1)]
    best = 0
    for tail in combinations(range(1, T+1), n-1):
        mask = 0
        for x, y in combinations((0, *tail), 2):
            mask |= masks[y-x]
        best = max(best, mask.bit_count())
    return best


def clip(poly, values):
    # Retain a closed half-plane in barycentric coordinates for the three
    # gaps (a,b,1-a-b). Reject a final polygon of zero area for strict tests.
    out = []
    for (x, y), (u, v) in zip(poly, poly[1:]+poly[:1]):
        z = values[0]*x + values[1]*y + values[2]*(1-x-y)
        w = values[0]*u + values[1]*v + values[2]*(1-u-v)
        if z >= 0:
            out.append((x, y))
        if z*w < 0:
            f = z/(z-w)
            out.append((x+f*(u-x), y+f*(v-y)))
    return out


def relaxed_types(r):
    # Any six distinct bins give d_j > r^(j-i-1) d_i for j>i, even
    # with negative indices, any phase and arbitrarily many skipped bins.
    forms = [tuple(F(i <= k < j) for k in range(3)) for i, j in combinations(range(4), 2)]
    positive = 0
    for order in permutations(forms):
        poly = [(F(0), F(0)), (F(1), F(0)), (F(0), F(1))]
        for j, dj in enumerate(order):
            for i, di in enumerate(order[:j]):
                c = tuple(x-r**(j-i-1)*y for x, y in zip(dj, di))
                assert any(c)
                poly = clip(poly, c)
                if not poly:
                    break
            if not poly:
                break
        area2 = sum(x*v-y*u for (x,y), (u,v) in zip(poly, poly[1:]+poly[:1]))
        positive += area2 > 0
    return positive


def below_four(r):
    if r**3 <= r*r+1:
        a, b = F(1), 1/(r-1)
        c = r*(a+b)
        scale = 1/(a+b+c)
    else:
        a, b, c = r**3-r*r, r*r, r**4
        # Put each of the six lags strictly inside its prescribed bin.
        ds = (a, b, a+b, c, b+c, a+b+c)
        scale = (1 + max(r**i/d for i, d in enumerate(ds)))/2
    return tuple(scale*d for d in (0, a, a+b, a+b+c))


def bins(points, r):
    ds = [y-x for x,y in combinations(points, 2)]
    edge, k = F(1), 0
    while min(ds) < edge:
        edge /= r
        k -= 1
    edges = [edge]
    while edges[-1] <= max(ds):
        edges.append(edges[-1]*r)
    return {k+bisect_right(edges, d)-1 for d in ds}


if __name__ == '__main__':
    assert bins((0,1,2,3), F(2)) == {0,1}
    assert bins((0,1,4,16), F(2)) == set(range(5))
    sizes = [(n, 48 if n <= 5 else 28) for n in range(2,7)]
    print('integer schedule counts', [comb(T, n-1) for n,T in sizes])
    for r in map(F, ('5/4','7/5','3/2','8/5','13/8','7/4','2','5/2')):
        row = [integer_window(n,T,r) for n,T in sizes]
        types = relaxed_types(r)
        print(r, row, 'surviving real order types', types, flush=True)
        if r*r >= r+1:
            assert types == 0 and all(v <= 2*n-3 for (n,T),v in zip(sizes,row))
        else:
            assert types > 0 and len(bins(below_four(r),r)) == 6
