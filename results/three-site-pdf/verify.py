"""Exact standalone checks. Python 3 standard library, typically <2 s, <30 MB."""
from collections import Counter
from itertools import product
from math import isqrt
from time import monotonic


def differences(motif, n):
    return Counter(tuple((y-x) % n for x, y in zip(p, q))
                   for p in motif for q in motif)


def periods(motif, n):
    # All motifs include zero, so every translation class is itself a site.
    return {p for p in motif if
            {tuple((x+y) % n for x, y in zip(p, s)) for s in motif} == set(motif)}


def histogram(motif, n, form, limit):
    # Each of the planar forms below bounds each squared coordinate by 2*form.
    width = isqrt(2*limit)
    delta = differences(motif, n)
    out = Counter()
    for x, y in product(range(-width, width+1), repeat=2):
        length = form(x, y)
        multiplicity = delta[x % n, y % n]
        if length <= limit and multiplicity:
            out[length] += multiplicity
    return out


def gram(u, v, h):
    def dot(a, b):
        return a[0]*b[0] + h*a[1]*b[1]
    return dot(u, u), dot(u, v), dot(v, v)


def orbit(u, n):
    return tuple(sorted(min(x % n, -x % n) for x in u))


def published_square():
    # Encode a coordinate as (a+b*sqrt(3))/4. Integer translations change
    # only a, by a multiple of four. The table parameter b in PROOF.md
    # equals (sqrt(3)-1)/4.
    zero = (0, 0)
    a = [(zero, zero), (zero, (-2, 2)), ((-1, 1), (1, 1))]
    b = [(zero, zero), (zero, (6, -2)), ((1, 1), (5, -1))]

    def absolute_class(left, right):
        c, d = (y-x for x, y in zip(left, right))
        return min((c % 4, d), (-c % 4, -d))

    for i, j in product(range(3), repeat=2):
        def edge(motif):
            return sorted(absolute_class(x, y) for x, y in zip(motif[i], motif[j]))
        assert edge(a) == edge(b)


def plane():
    published_square()
    oblique = ([(0, 0), (3, 1), (1, 3)], [(0, 0), (3, 2), (2, 0)])
    hexagonal = ([(0, 0), (0, 1), (0, 2)], [(0, 0), (0, 1), (2, 1)])
    square = ([(0, 0), (0, 2), (1, 5)], [(0, 0), (0, 6), (5, 7)])
    rectangular = ([(0, 0), (1, 1), (3, 3)], [(0, 0), (0, 2), (2, 2)])
    for name, (a, b), n, form, sizes in [
        ('Fig 3(a)', oblique, 4, lambda x, y: (4*x+y)**2+55*y*y, (1, 1)),
        ('Fig 4(a)', hexagonal, 3, lambda x, y: x*x+x*y+y*y, (3, 1)),
        ('Fig 4(c) rational specialization', square, 8, lambda x, y: x*x+y*y, (1, 1)),
        ('Fig 4(e)', rectangular, 4, lambda x, y: x*x+3*y*y, (1, 1)),
    ]:
        assert (len(periods(a, n)), len(periods(b, n))) == sizes
        left, right = (histogram(m, n, form, 900) for m in (a, b))
        assert left == right and left[0] == 3
        print(name, len(left)-1, 'positive shells through squared distance 900')
    # The two index-four overlattices in each vacancy construction.
    assert gram((-3, 1), (13, 1), 55) == gram((8, 0), (2, -2), 55) == (64, 16, 224)
    assert gram((1, 1), (3, -1), 3) == gram((2, 0), (0, 2), 3) == (4, 0, 12)
    for motifs in (oblique, rectangular):
        for motif in motifs:
            delta = differences(motif, 4)
            assert sorted(delta.values()) == [2, 2, 2, 3]
    def square_key(motif):
        cnt = Counter()
        for d, c in differences(motif, 8).items():
            cnt[orbit(d, 8)] += c
        return cnt
    assert square_key(square[0]) == square_key(square[1])
    assert differences(square[0], 8) != differences(square[1], 8)
    assert square_key(square[0]) != square_key([(0, 0), (0, 6), (4, 7)])
    # Both cyclic motifs meet the paper's support-inclusion condition.
    s, t = [differences([(i,) for i in m], 7) for m in ((0, 1, 2, 4), (0, 1, 2, 3))]
    assert set(s) == set(t) and (s[(1,)], t[(1,)]) == (2, 3)


def spatial():
    n = 12
    lattice = {(k, k, k) for k in (0, 3, 6, 9)}
    def shifted(v):
        return {tuple((x+y) % n for x, y in zip(h, v)) for h in lattice}
    v, w = (1, 2, 8), (1, 4, 7)
    a, b = shifted(v), shifted(w)
    assert Counter(orbit(u, n) for u in a) == Counter(orbit(u, n) for u in b)
    assert periods(lattice | a, n) == periods(lattice | b, n) == lattice
    for k in range(4):
        x, y, z = (c+3*k for c in v)
        image = (-y, x, -z) if k % 2 == 0 else (-z, x, -y)
        assert all((p-q-3*(k-1)) % n == 0 for p, q in zip(image, w))
    shells = [Counter(), Counter()]
    bonds = [set(), set()]
    limit = 900
    width = isqrt(limit)
    for u in product(range(-width, width+1), repeat=3):
        t = sum(x*x for x in u)
        if t > limit:
            continue
        res = tuple(x % n for x in u)
        for i, m in enumerate((lattice | a, lattice | b)):
            if res in m:
                shells[i][t] += 1
                if t in (21, 27):
                    bonds[i].add((t, u))
    assert shells[0] == shells[1] and shells[0][0] == 1
    for group, shortest in zip(bonds, ((1, 2, -4), (-2, 1, 4))):
        assert group == {(27, (3, 3, 3)), (27, (-3, -3, -3)), (21, shortest)}
    assert abs(sum((1, 2, -4))) == 1 and abs(sum((-2, 1, 4))) == 3
    assert Counter(orbit(u, n) for u in a) != Counter(orbit(u, n) for u in shifted((1, 4, 6)))
    print('Spatial pair:', len(shells[0])-1, 'positive shells through squared distance 900')


if __name__ == '__main__':
    start = monotonic()
    plane()
    spatial()
    print(f'All exact checks passed ({monotonic()-start:.2f} s).')
