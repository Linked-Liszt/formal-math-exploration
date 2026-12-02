"""Run with python3 (no packages). Exact rational dual and 600-cell walk check.
Typical memory below 200 MB. See PROOF.md for the geometric reductions.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product
from operator import add, neg


def chebyshev(n, x):
    prev, curr = F(1), x
    for _ in range(n):
        prev, curr = curr, 2*x*curr - prev
    return prev


# D, h, alpha, beta, and triples (cos lag, shift of square, multiplier)
def certificates():
    yield 4, '0.2477', '6.4161', '5.6716', [
        (-1, '-1/8', '.3362'), ('1/2', '-3/8', '.95'),
        ('1/2', '-1/4', '.68'), ('7/12', '-1/4', '1.55')]
    yield 6, '.20366', '16.58785', '13.38648', [
        (-1, 0, '.5014'), ('-11/12', 0, '.4782'), ('-2/3', 0, '.0314'),
        ('-7/12', 0, '.5474'), ('-1/4', 0, '1.09'), ('-1/6', 0, '.0932'),
        ('3/4', '-3/8', '.0984'), ('5/6', '-1/8', '6.979')]


def dual(d, h, alpha, beta, triples):
    h, alpha, beta = map(F, (h, alpha, beta))
    triples = [tuple(map(F, row)) for row in triples]
    assert all(abs(x) <= 1 and t >= 0 for x, y, t in triples)
    assert 0 < h < F(1, 2)
    cutoff = 12
    assert (1-2*h)*cutoff**2 >= alpha + sum(abs(2*y*t) for x,y,t in triples)
    assert h*cutoff**2 >= beta + sum(t for x,y,t in triples)
    bound = d*(alpha+beta-sum(t*y*y for x,y,t in triples))
    for n in range(cutoff):
        ca = (1-2*h)*n*n-alpha
        cb = h*n*n-beta
        for x,y,t in triples:
            c = chebyshev(n,x)
            ca += 2*y*t*c
            cb -= t*c
        bound += cb if n == 0 else 2*min(0,ca,cb)
    return bound/d


def orbit_moments(frequencies):
    """Constant coefficients of real monomials, before scaling by 1/sqrt(k)."""
    for degree in range(1,4):
        for indices in combinations_with_replacement(range(2*len(frequencies)),degree):
            sine_count = sum(i%2 for i in indices)
            numerator = 0
            for signs in product((-1,1),repeat=degree):
                if sum(s*frequencies[i//2] for i,s in zip(indices,signs)) == 0:
                    sign = 1
                    for i,s in zip(indices,signs):
                        if i%2:
                            sign *= s
                    numerator += sign
            # The denominator is 2^degree times i^sine_count.
            expected = 0
            if degree==2 and indices[0]==indices[1]:
                expected = 2 if sine_count==0 else -2
            if numerator != expected:
                return False
    return True


# Pairs encode a+b*phi, with phi^2=1+phi.
def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def scale(k, x):
    return k*x[0], k*x[1]


def mul(x, y):
    a,b = x
    c,d = y
    return a*c+b*d, a*d+b*c+b*d


def geometry():
    zero, one, phi = (0,0), (1,0), (0,1)
    vs = set()
    for p in permutations(range(4)):
        even = sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))%2 == 0
        types = [[(2,0),zero,zero,zero], [one]*4]
        if even:
            types.append([zero,one,phi,(-1,1)])
        for coords in types:
            for signs in product((-1,1),repeat=4):
                vs.add(tuple(scale(s,coords[i]) for i,s in zip(p,signs)))
    vs = sorted(vs)
    # Inputs are twice the unit coordinates. Output is twice the unit dot.
    def dot(x,y):
        result = zero
        for a,b in zip(x,y):
            result = plus(result,mul(a,b))
        assert all(k%2==0 for k in result)
        return tuple(k//2 for k in result)
    dots = [[dot(x,y) for y in vs] for x in vs]
    nbr = [[j for j,r in enumerate(row) if r==phi] for row in dots]
    assert len(vs)==120 and all(len(js)==12 for js in nbr)
    # Union of radial transitions over ALL choices of projection vertex.
    adj = defaultdict(set)
    for row in dots:
        for i,js in enumerate(nbr):
            adj[row[i]].update(row[j] for j in js)
    return dots,nbr,adj


def defect(u,w):
    uu,ww,uw = mul(u,u),mul(w,w),mul(u,w)
    linear = plus(u,w)
    squares = plus(plus(uu,ww),(-2,0))
    cross = plus(scale(2,uw),(0,-1))
    cubic = plus(mul((4,1),plus(mul(u,uu),mul(w,ww))),scale(6,mul(uw,linear)))
    return linear+squares+cross+cubic


def radial_cycles(adj):
    root = ((2,0),(0,)*8)
    increments = {(u,w):defect(u,w) for u in adj for w in adj[u]}
    def steps(state):
        u,z = state
        for w in adj[u]:
            yield w,tuple(map(add,z,increments[u,w]))
    layers = [{root}]
    for _ in range(11):
        layers.append({nxt for state in layers[-1] for nxt in steps(state)})
    good = {s for s in layers[-1] if (s[0],tuple(map(neg,s[1]))) in layers[-1]}
    assert len(layers[-1])==141760 and len(good)==108
    layers[-1] = good
    for i in reversed(range(11)):
        layers[i] = {s for s in layers[i] if any(t in layers[i+1] for t in steps(s))}
    by_end = defaultdict(list)
    def collect(s, word):
        if len(word)==11:
            by_end[s].append(word)
            return
        for t in steps(s):
            if t in layers[len(word)+1]:
                collect(t,word+(t[0],))
    collect(root,())
    assert sum(map(len,by_end.values()))==472
    return [(root[0],)+a+b[-2::-1] for (u,z),first in by_end.items()
            for a in first for b in by_end[u,tuple(map(neg,z))]]


def graph_check():
    dots,nbr,adj = geometry()
    cycles = radial_cycles(adj)
    assert len(cycles)==1298
    masks = [defaultdict(int) for _ in range(22)]
    for k,word in enumerate(cycles):
        for i,r in enumerate(word):
            masks[i][r] |= 1<<k
    all_cycles = (1<<len(cycles))-1
    counts = [0]*8
    def extend(path, feasible):
        t = len(path)
        counts[t] += 1
        if t==7:
            return
        for v in nbr[path[-1]]:
            new_center = all_cycles
            updated = []
            for s,p in enumerate(path):
                r = dots[v][p]
                new_center &= masks[(s-t)%22][r]
                old = feasible[s] & masks[t-s][r]
                if not (new_center and old):
                    break
                updated.append(old)
            else:
                extend(path+[v],updated+[new_center])
    for v in range(120):
        extend([v],[all_cycles])
    assert counts==[120*c for c in (0,1,12,72,252,312,132,0)]
    print('600-cell viable prefixes of 1 through 7 vertices:',counts[1:])


if __name__=='__main__':
    for args,target in zip(certificates(),(F(17,4),F(48,5))):
        b = dual(*args)
        print('D =',args[0],'squared speed >=',b,'>',target)
        assert b > target
    # Compare lengths by squaring positive multiples of pi.
    for denom,ns in [(2,[]),(3,[13]),(5,[21,22])]:
        assert [n for n in range(1,100) if 17*denom**2<=n*n<20*denom**2]==ns
    assert orbit_moments((1,3)) and orbit_moments((1,3,5))
    assert not orbit_moments((1,2))
    graph_check()
