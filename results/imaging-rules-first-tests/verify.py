"""Exact first tests, Python 3 standard library. One worker, <1 GB. Run without -O."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, gcd
import argparse


def sites(h, w):
    return tuple(product(range(h), range(w)))


def subsets(grid):
    for k in range(len(grid) + 1):
        yield from combinations(grid, k)


def normalize(s):
    if not s:
        return ()
    a, b = map(min, zip(*s))
    return tuple(sorted((i-a, j-b) for i, j in s))


def inverse(s):
    return normalize([(-i, -j) for i, j in s])


def canonical(s):
    return min(normalize(s), inverse(s))


def extent(s):
    return tuple(max(v)+1 for v in zip(*s)) if s else (0, 0)


def corr(s, values):
    c = Counter()
    for (i, j), a in zip(s, values):
        for (k, l), b in zip(s, values):
            c[i-k, j-l] += a*b
    return c


def cdi():
    for h, w in [(2, 2), (3, 3), (3, 4), (4, 4)]:
        orbits = Counter(canonical(s) for s in subsets(sites(h, w)))
        lags = tuple(product(range(1-h, h), range(1-w, w)))
        data = defaultdict(list)
        for s in orbits:
            c = corr(s, [1]*len(s))
            data[bytes(c[d] for d in lags)].append(s)
        # Encode full lag signatures injectively in base 256 after folding.
        eligible = {k: v[0] for k, v in data.items() if len(v) == 1}
        def counts(shapes):
            return (sum(orbits[s] for s in shapes),
                    sum(orbits[s] for s in shapes if extent(s) == (h, w)))
        print("CDI eligible", h, w, counts(eligible.values()))
        for p, q in product(range(h, 2*h), range(w, 2*w)):
            weights = [1 << (8*((i%p)*q+j%q)) for i, j in lags]
            def fold(k):
                return sum(x*y for x, y in zip(k, weights))
            folded = {k: fold(k) for k in data}
            bins = Counter(folded.values())
            tight_bins = Counter(folded[k] for k, group in data.items()
                                 if extent(group[0]) == (h, w))
            lost = [s for k, s in eligible.items() if bins[folded[k]] > 1]
            tight_rival = sum(orbits[s] for k,s in eligible.items()
                              if extent(s) == (h,w) and tight_bins[folded[k]] > 1)
            tight_min = min((len(s) for k,s in eligible.items()
                             if extent(s) == (h,w) and tight_bins[folded[k]] > 1),
                            default=None)
            if p == 2*h-2 or q == 2*w-2:
                assert tight_min == 2
            elif p < 2*h-1 or q < 2*w-1:
                assert tight_min == 3
            else:
                assert tight_min is None
            print("CDI", h, w, p, q, *counts(lost), tight_rival)
            assert bool(lost) == (p < 2*h-1 or q < 2*w-1)


def decode_reference(c, r, h, alpha):
    # Push all measured lags forward by (u,v) -> h*u+v. Several lags
    # may combine. Object sites themselves map injectively.
    line = Counter()
    for (u,v), count in c.items():
        line[h*u+v] += count
    n = max(d for d in line if line[d])
    if n == 0:
        return ()
    a = [0]*(n+1)
    a[0],a[n] = 1,alpha
    assert line[n] == alpha
    for k in range(1, n//2+1):
        residual = line[n-k] - sum(a[i]*a[n-k+i] for i in range(1,k))
        matches = [(l,b) for l,b in product((0,1),repeat=2)
                   if alpha*l+b == residual]
        (left,right), = matches
        a[k],a[n-k] = left,right
    start = h*r[0]+r[1]-n
    return tuple(divmod(start+i,h) for i in range(n) if a[i])


def holography():
    for w, h in [(2, 2), (3, 2), (3, 3), (4, 3)]:
        grid = sites(w, h)
        objects = [(s, corr(s, [1]*len(s))) for s in subsets(grid)]
        for j, g, a in product(range(h), range(w), (1, 2)):
            r = (w+g, j)
            bins = defaultdict(list)
            for s, c in objects:
                t = c.copy()
                t[0, 0] += a*a
                for u, v in s:
                    t[u-r[0], v-j] += a
                    t[r[0]-u, j-v] += a
                if a == 2:
                    assert decode_reference(t, r, h, a) == s
                bins[tuple(sorted(t.items()))].append(s)
            nontrivial = [v for v in bins.values() if len(v) > 1]
            pairs = refl = 0
            for fibre in nontrivial:
                for x, y in combinations(fibre, 2):
                    pairs += 1
                    refl += inverse(x+(r,)) == normalize(y+(r,))
            print("FTH", w, h, j, g, a, len(nontrivial),
                  sum(map(len, nontrivial)), pairs, refl)
            assert bool(pairs) == (a == 1 and g < w-1)


def subtract(u, v):
    return tuple(a-b for a,b in zip(u,v))


def positive_graph_rigid(groups):
    # Each isolated product enforces opposite log-ratios on its two ends.
    graph = [set() for _ in range(5)]
    for edges in groups.values():
        if len(edges) == 1:
            i,j = edges[0]
            graph[i].add(j)
            graph[j].add(i)
    fixed = set()
    sign = {}
    for i in range(5):
        if i in sign:
            continue
        sign[i] = 1
        queue = [i]
        odd = False
        for v in queue:
            for w in graph[v]:
                if w not in sign:
                    sign[w] = -sign[v]
                    queue.append(w)
                elif sign[w] == sign[v]:
                    odd = True
        if odd:
            fixed.update(queue)
    # A lag depending on just one remaining amplitude is linear in it
    # with strictly positive slope (all endpoints are distinct here).
    while True:
        old = len(fixed)
        for edges in groups.values():
            missing = {v for pair in edges for v in pair} - fixed
            if len(missing) == 1:
                fixed.update(missing)
        if len(fixed) == old:
            return old == 5


def affine_types():
    # All repeated unoriented differences give relations among five labels.
    unit = [tuple(int(i==j) for i in range(5)) for j in range(5)]
    edges = list(combinations(range(5), 2))
    diffs = [subtract(unit[i], unit[j]) for i,j in edges]
    equations = set()
    for a,b in combinations(diffs,2):
        for sign in (-1,1):
            v = tuple(x+sign*y for x,y in zip(a,b))
            divisor = gcd(*v) * (1 if next(x for x in v if x)>0 else -1)
            equations.add(tuple(x//divisor for x in v))
    counts = Counter()
    for rank in range(3):
        for rows in combinations(sorted(equations), rank):
            points = unit.copy()
            for row in rows:
                # Images of the five generators in the successive quotient.
                relation = tuple(sum(a*p[j] for a,p in zip(row, points))
                                 for j in range(5))
                pivot = next(j for j,b in enumerate(relation) if b)
                points = [tuple(a - Fraction(p[pivot], relation[pivot])*b
                                for a,b in zip(p,relation)) for p in points]
            S = set(points)
            if len(S) < 5:
                counts['coincident'] += 1
                continue
            groups = defaultdict(list)
            for i,j in edges:
                a,b = points[i],points[j]
                groups[min(subtract(a,b), subtract(b,a))].append((i,j))
            if positive_graph_rigid(groups):
                counts['odd'] += 1
                continue
            if any({subtract(tuple(2*t for t in c),p) for p in S} == S for c in S):
                counts['symmetric'] += 1
                continue
            # Look for a three-term progression and a parallel two-point row.
            spacings = set()
            for a,b in ((a,b) for a in S for b in S if a != b):
                step = subtract(b,a)
                c = tuple(x+y for x,y in zip(b,step))
                if c in S:
                    d,e = S-{a,b,c}
                    for k in (1,2):
                        if tuple(k*x for x in step) in (subtract(d,e), subtract(e,d)):
                            spacings.add(k)
            assert len(spacings) == 1, (rows, points)
            counts['row spacing '+str(spacings.pop())] += 1
    print("AFFINE", len(equations), dict(counts))


def asymmetric():
    raw = 0
    for k in range(6):
        count = classes = 0
        examples = Counter()
        for s in combinations(sites(3, 4), k):
            raw += 3**k
            if k < 3 or normalize(s) == inverse(s):
                continue
            (a, b), (c, d) = s[:2]
            if all((c-a)*(v-b) == (d-b)*(u-a) for u, v in s):
                continue
            count += 1
            # Pack the signed two-dimensional lag with stride 7; no carry
            # because each coefficient is <=5*9. Use distinct powers per site.
            powers = [256**(7*i+j) for i, j in s]
            reverse = [256**(17-7*i-j) for i, j in s]
            bins = Counter()
            for v in product((1, 2, 3), repeat=k):
                f = sum(x*y for x, y in zip(powers, v))
                rev = sum(x*y for x, y in zip(reverse, v))
                bins[f*rev] += 1
            hist = tuple(sorted(Counter(n for n in bins.values() if n > 1).items()))
            if hist:
                assert k == 5
                examples[canonical(s), hist] += 1
            classes += bool(hist)
        print("SUP total", k, count, classes)
        for (s, hist), copies in sorted(examples.items()):
            print("SUP", ''.join(str(4*i+j)+',' for i, j in s), hist, copies)
    assert raw == sum(comb(12, k)*3**k for k in range(6))
    print("SUP raw", raw)


@cache
def exit_corr(e):
    return tuple(sum(a*b for a, b in zip(e, e[d:])) for d in range(5))


def blind():
    for shifts in [(0, 2, 4), (0, 1, 2, 4), (0, 2, 3, 4), tuple(range(5))]:
        bins = defaultdict(list)
        for x in product((1, 2), repeat=9):
            for w in product((1, 2), repeat=5):
                exits = tuple(tuple(a*b for a,b in zip(w, x[s:])) for s in shifts)
                bins[tuple(map(exit_corr, exits))].append((x, w, exits))
        if len(shifts) >= 4:
            for fibre in bins.values():
                if len(fibre) == 2 and fibre[0][2] != fibre[1][2]:
                    x,w,_ = fibre[0]
                    y,v,_ = fibre[1]
                    assert x == y and x[2:] == x[:-2] and w == v[::-1]
        for distinct in (False, True):
            counts = Counter()
            example = None
            hist = Counter()
            for sig, fibre in bins.items():
                if distinct and len(set(sig)) < len(sig):
                    continue
                hist[len(fibre)] += 1
                for x,w,e in fibre:
                    kinds = set()
                    for y,v,f in fibre:
                        if (x,w) == (y,v):
                            continue
                        if e != f:
                            kind = 'different'
                            if example is None:
                                example = (x,w,y,v)
                        elif all(a*y[0] == b*x[0] for a,b in zip(x,y)) and all(
                                a*x[0] == b*y[0] for a,b in zip(w,v)):
                            kind = 'scale'
                        else:
                            kind = 'same'
                        kinds.add(kind)
                        counts['directed_'+kind] += 1
                    for kind in kinds:
                        counts[kind] += 1
            print("BLIND", shifts, distinct, sorted(hist.items()), dict(counts))
            print("EX", example)


def witnesses():
    a, b = ((0,0),(2,2)), ((2,0),(0,2))
    c, d = [corr(s,(1,1)) for s in (a,b)]
    def fold(c):
        out = Counter()
        for (i,j), v in c.items():
            out[i%4,j%5] += v
        return out
    assert c != d and fold(c) == fold(d)
    # Exhaust the unaliased binary fibres of the two endpoints.
    for s, sig in [(a,c),(b,d)]:
        assert {canonical(t) for t in subsets(sites(3,3))
                if corr(t,(1,)*len(t)) == sig} == {canonical(s)}
    r = (2,0)
    u,v = ((0,1),(1,1),r), ((0,1),(1,0),r)
    assert corr(u,(1,1,1)) == corr(v,(1,1,1))
    assert corr(u,(1,1,2)) != corr(v,(1,1,2))
    s = ((0,0),(1,0),(2,0),(0,1),(1,1))
    assert normalize(s) != inverse(s)
    assert corr(s,(1,3,2,1,2)) == corr(s,(2,3,1,2,1))

    def frames(x,w,shifts):
        return tuple(tuple(a*b for a,b in zip(w,x[s:])) for s in shifts)
    x,w = (1,1,1,1,1,1,2,1,1), (1,1,1,2,1)
    y,v = (1,2,1,1,1,2,2,1,1), (1,)*5
    regular = (0,2,4)
    e,f = frames(x,w,regular),frames(y,v,regular)
    sig = tuple(map(exit_corr,e))
    assert e != f and len(set(sig)) == 3 and sig == tuple(map(exit_corr,f))
    for s in (1,3):
        assert exit_corr(frames(x,w,[s])[0]) != exit_corr(frames(y,v,[s])[0])
    x,w = (1,2,1,2,1,2,1,2,1), (1,1,1,1,2)
    e,f = frames(x,w,range(5)),frames(x,w[::-1],range(5))
    assert e != f and tuple(map(exit_corr,e)) == tuple(map(exit_corr,f))


def weights():
    s = ((0,0),(1,0),(2,0),(0,1),(1,1))
    bins = defaultdict(set)
    for v in product(range(1,7),repeat=5):
        key = tuple(sorted(corr(s,v).items()))
        bins[key].add(v)
    for fibre in bins.values():
        for a,b,c,d,e in fibre:
            predicted = {(a,b,c,d,e)}
            if d != e and b*d*e == a*e*e+c*d*d:
                twin = (Fraction(a*e,d), a+c, Fraction(c*d,e), e,d)
                if all(t.denominator == 1 and 1 <= t <= 6 for t in twin):
                    predicted.add(twin)
            assert predicted == fibre
    print("WEIGHTS", Counter(map(len,bins.values())))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--witnesses-only', action='store_true')
    args = parser.parse_args()
    witnesses()
    print("Four witness checks passed.")
    if not args.witnesses_only:
        for func in (cdi, holography, asymmetric, affine_types, weights, blind):
            func()
