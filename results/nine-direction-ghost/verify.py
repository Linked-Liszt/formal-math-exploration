"""Exact A3 finite searches. Run without -O. Standard library, single worker."""
import argparse
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, gcd
from pathlib import Path
import json

SEED = ((1, 0), (0, 1), (1, 1), (1, -1), (2, 1), (1, 2))
KNOWN = SEED + ((2, -1), (3, 1), (1, -3), (4, 3))

class BinaryProductFound(Exception):
    """Carries the signed sites when an exclusion threshold is attained."""

def stencil(dirs):
    terms = {(0, 0): 1}
    for a, b in dirs:
        updated = Counter(terms)
        for (x, y), c in terms.items():
            updated[x+a, y+b] -= c
        terms = {p: c for p, c in updated.items() if c}
    return terms

def histograms(dirs, n):
    s = stencil(dirs)
    assert distinct((), dirs)
    assert len(s) == 2*n and all(abs(c) == 1 for c in s.values())
    for a, b in dirs:
        bins = Counter()
        for (x, y), c in s.items():
            bins[a*y-b*x] += c
        assert not any(bins.values())

def search_height(m, checkpoint):
    directions = [(0,1)] + [(a,b) for a in range(1,5) for b in range(-4,5) if gcd(a,b)==1]
    stride = 100
    offsets = [0, 1, stride, stride+1]
    # Both coordinate minima zero; include the one-site mask.
    quotients = [tuple(shift for i, shift in enumerate(offsets) if mask >> i & 1)
                 for mask in range(1,16) if mask & 3 and mask & 5]
    target = (30,32,34) if m == 9 else (36,38)
    counts = []
    for i, (x,y) in enumerate(directions[:len(directions)-m+1]):
        def chunk():
            count = 0
            for others in combinations(directions[i+1:], m-1):
                dirs = ((x,y),) + others
                f = 1
                for a,b in dirs:
                    f ^= f << (a*stride+b)
                for q in quotients:
                    g = 0
                    for off in q:
                        g ^= f << off
                    if g.bit_count() in target:
                        raise ValueError(("parity candidate", dirs, q, g.bit_count()))
                count += 1
            return count
        counts.append(cached(checkpoint, f'height-{m}-{i}', chunk))
    assert sum(counts) == comb(24,m)
    print('Height four, m, sets, quotients per set:', m, sum(counts), len(quotients), flush=True)

def cached(folder, label, compute):
    if folder is None:
        return compute()
    path = folder / (label+'.json')
    if not path.exists():
        result = compute()
        path.with_suffix('.new').write_text(json.dumps(result))
        path.with_suffix('.new').replace(path)
    return json.loads(path.read_text())


def det(r,s,t):
    return sum(r[i]*(s[(i+1)%3]*t[(i+2)%3]-s[(i+2)%3]*t[(i+1)%3]) for i in range(3))

def canon(row):
    return next((tuple(a if c>0 else -a for a in row) for c in row if c), row)

def basis_types():
    rows = sorted({canon(r) for r in product((-1,0,1),repeat=3) if any(r)})
    bases = {b for b in combinations(rows,3) if det(*b)}
    while bases:
        basis = min(bases)
        for order in permutations(range(3)):
            for signs in product((-1,1), repeat=3):
                mapped = [canon(tuple(r[i]*s for i,s in zip(order,signs))) for r in basis]
                bases.discard(tuple(sorted(mapped)))
        yield basis

def extension(seed, max_n, checkpoint, orbit=None):
    # Linear encoding is injective on the bounded displacements used below.
    base = stencil(seed) if orbit is None else hex_seed(*orbit)
    tag = str(len(seed)) if orbit is None else f'hex-{orbit[0]}-{orbit[1]}'
    stride = max(4096, 128*(1+max(abs(c) for pt in base for c in pt)))
    encode = lambda p: p[0]*stride+p[1]
    def decode(a):
        y = (a+stride//2)%stride-stride//2
        return ((a-y)//stride, y)
    assert all(abs(c)==1 for c in base.values())
    diff = {sign: Counter() for sign in (-1,1)}
    for u, c in base.items():
        for v, e in base.items():
            diff[c*e][encode(u)-encode(v)] += 1
    rows = sorted({canon(r) for r in product((-1,0,1),repeat=3) if any(r)})
    def sign(r):
        return 1 if sum(map(abs,r))%2 else -1
    def first_rep(v):
        if orbit is None:
            return v >= 0
        x,y = decode(v)
        return v == min(encode(p) for p in hex_images(x,y))
    def chunk(basis):
        a,b,c = basis
        d = det(a,b,c)
        denom = abs(d)
        unit = 1 if d>0 else -1
        # Map displacement observations into the three unknown displacements.
        def cross(r,s):
            return tuple(r[(i+1)%3]*s[(i+2)%3]-r[(i+2)%3]*s[(i+1)%3] for i in range(3))
        cols = [tuple(unit*t for t in col) for col in (cross(b,c),cross(c,a),cross(a,b))]
        options = []
        for j,r in enumerate(basis):
            offsets = diff[sign(r)]
            # Global negation of all three offsets is harmless: each difference
            # histogram is symmetric, and the base is centrally symmetric up to sign.
            options.append([tuple(t*v for t in cols[j]) for v in offsets if j or first_rep(v)])
        rank_tests = []
        for r in rows:
            mult = 2**(3-sum(map(abs,r)))
            rank_tests.append((r,{denom*k:mult*h for k,h in diff[sign(r)].items()}))
        candidates = screened = 0
        for p,q in product(*options[:2]):
            left = tuple(x+y for x,y in zip(p,q))
            for t in options[2]:
                v,w,z = (x+y for x,y in zip(left,t))
                candidates += 1
                vd = [decode(e) for e in (v,w,z)]
                if not distinct(seed,vd):
                    continue
                pairs = sum(h.get(r[0]*v+r[1]*w+r[2]*z,0) for r,h in rank_tests)
                if pairs < (8*len(base)-2*max_n)//2:
                    continue
                screened += 1
                dirs = tuple((denom*x,denom*y) for x,y in seed)+tuple(vd)
                s = {(denom*x,denom*y):value for (x,y),value in base.items()}
                for dx,dy in vd:
                    updated = Counter(s)
                    for (x,y),value in s.items():
                        updated[x+dx,y+dy] -= value
                    s = {pt:value for pt,value in updated.items() if value}
                if len(s)<=2*max_n and all(abs(a)==1 for a in s.values()):
                    raise BinaryProductFound(dirs, s)
        return candidates, screened
    totals = Counter()
    for i,basis in enumerate(basis_types()):
        n,s = cached(checkpoint,f'ext-{tag}-{i}',lambda:chunk(basis))
        totals.update(bases=1, assignments=n, expanded=s)
    return dict(totals)

def distinct(seed, new):
    for i,(x,y) in enumerate(new):
        if not (x or y) or any(x*b==y*a for a,b in (*seed,*new[:i])):
            return False
    return True

def hex_images(x,y):
    for _ in range(6):
        yield (x,y)
        yield (x-y,-y)
        x,y = x-y,x

def hex_seed(x,y):
    points = list(hex_images(x,y))
    assert len(set(points)) == 12
    return {point: (-1)**i for i,point in enumerate(points)}

def orbit_family(checkpoint):
    seeds = [(h,k) for h in range(3,33) for k in range(1,(h+1)//2) if gcd(h,k)==1]
    seeds.append((10007,1))
    totals = Counter()
    for seed in seeds:
        totals.update(extension(SEED,17,checkpoint,seed))
    print('Six-direction dihedral seeds:', len(seeds), dict(totals), flush=True)

def bounded_steps(m, checkpoint):
    """All pure products with nonprimitive steps allowed, step height <= 4."""
    dirs = [(0,1)]+[(a,b) for a in range(1,5) for b in range(-4,5) if gcd(a,b)==1]
    groups = [[(j*a,j*b) for j in range(1,1+4//max(abs(a),abs(b)))] for a,b in dirs]
    options = [[(v,100*v[0]+v[1]) for v in group] for group in groups]
    targets = {30,32,34} if m==9 else {36,38}
    def chunk(start, first, shift):
        visits = survivors = 0
        path = [first]
        def visit(i, remaining, mask):
            nonlocal visits, survivors
            if remaining==1:
                for group in options[i:]:
                    for v,off in group:
                        visits += 1
                        if (mask ^ (mask << off)).bit_count() in targets:
                            survivors += 1
                            array = stencil(path+[v])
                            if all(abs(c)==1 for c in array.values()):
                                raise BinaryProductFound(path+[v],array)
                return
            for j in range(i,len(options)-remaining+1):
                for v,off in options[j]:
                    path.append(v)
                    visit(j+1,remaining-1,mask ^ (mask << off))
                    path.pop()
        visit(start+1,m-1,1^(1<<shift))
        return visits,survivors
    total = Counter()
    for i,group in enumerate(options[:len(groups)-m+1]):
        for j,(v,shift) in enumerate(group):
            count,hits = cached(checkpoint,f'steps-{m}-{i}-{j}',lambda:chunk(i,v,shift))
            total.update(products=count,parity_candidates=hits)
    counts = [1]
    for group in groups:
        counts = [x+y for x,y in zip(counts+[0],[0]+[len(group)*x for x in counts])]
    assert total['products']==counts[m]
    print('Pure products, step height four, m =',m,dict(total),flush=True)

def centered_moment_controls():
    def moment(array, degree, cx, cy, scale=1):
        return [sum(s*(scale*x-cx)**i*(scale*y-cy)**(degree-i) for (x,y),s in array.items())
                for i in range(degree+1)]
    # Lower-degree (2,3) intersection with no central inversion symmetry.
    smaller = {}
    x,y = 3,1
    for _ in range(3):
        smaller[x+12,y-9] = 1
        smaller[x-y+12,-y-9] = -1
        x,y = -y,x-y
    assert len(smaller)==6 and any(moment(smaller,3,12,-9))
    assert any(moment(smaller,4,0,0)) and not any(moment(smaller,4,12,-9))
    # A nonminimal nine-direction ghost can fail the tenth central-moment test.
    large = {(x+dx,y):c*factor for (x,y),c in stencil(KNOWN[:9]).items()
             for dx,factor in [(0,1),(100,1),(300,-1)]}
    assert len(large)==108
    sx = sum(x for x,y in large)
    sy = sum(y for x,y in large)
    assert any(moment(large,10,sx,sy,len(large)))

def spanning_control():
    """Direct line counts of the 24-per-colour upper control in three dimensions."""
    dirs = KNOWN[:8]
    sites = {(x,y,z):sign*(-1)**z for (x,y),sign in stencil(dirs).items() for z in (0,1)}
    assert Counter(sites.values())=={-1:24,1:24}
    for a,b,c in [(x,y,0) for x,y in dirs]+[(0,0,1)]:
        counts = Counter()
        for (x,y,z),sign in sites.items():
            counts[b*z-c*y,c*x-a*z,a*y-b*x] += sign
        assert not any(counts.values())
    print("Nine spanning 3D directions, 24 sites per colour: all line sums match.")

def positive_controls():
    for seed, orbit, size in [(SEED,(3,1),18),(KNOWN[:7],None,20)]:
        try:
            extension(seed,size,None,orbit)
        except BinaryProductFound as found:
            dirs, array = found.args
            assert len(array)==2*size and distinct((),dirs)
            for x,y in dirs:
                counts = Counter()
                for (a,b),weight in array.items():
                    counts[x*b-y*a] += weight
                assert not any(counts.values())
        else:
            raise AssertionError("missed positive control")
    print("Both three-step positive controls passed.",flush=True)

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--checkpoint', type=Path)
    args = parser.parse_args()
    if args.checkpoint:
        args.checkpoint.mkdir(parents=True, exist_ok=True)
    for m, n in [(9,18),(10,20)]:
        histograms(KNOWN[:m], n)
        search_height(m, args.checkpoint)
    print("Six-factor seed",extension(SEED, 17, args.checkpoint),flush=True)
    print("Seven-factor seed",extension(KNOWN[:7], 19, args.checkpoint),flush=True)
    orbit_family(args.checkpoint)
    positive_controls()
    spanning_control()
    centered_moment_controls()
    for m in (9,10):
        bounded_steps(m,args.checkpoint)
