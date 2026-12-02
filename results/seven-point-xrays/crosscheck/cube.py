"""Exhaust both specimens on the two-site cube, then direction systems at span 5,6."""
from collections import Counter
from itertools import combinations,permutations,product
from math import gcd


def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b): return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))


def tiny():
    sites=list(product(range(2),repeat=3))
    dirs={tuple(y-x for x,y in zip(a,b)) for a,b in combinations(sites,2)}
    # Other directions separate all eight points.
    sets=[list(combinations(sites,k)) for k in range(9)]
    possible=Counter()
    for layer in sets:
        buckets={}
        for v in dirs:
            by_signature={}
            for i,obj in enumerate(layer):
                sig=tuple(sorted(cross(q,v) for q in obj))
                for j in by_signature.setdefault(sig,[]): buckets[i,j]=buckets.get((i,j),0)+1
                by_signature[sig].append(i)
        possible.update(buckets.values())
    assert max(possible)<7
    print('2-cube maximum number of matching distinct directions:',max(possible))


def systems(width):
    # At most two vectors lie in each coordinate plane, so the other
    # six contribute at least 4 units in a coordinate of a given vector.
    b=width-4
    directions=sorted(v for v in product(range(-b,b+1),repeat=3) if v>(0,0,0) and gcd(*v)==1)
    def extend(selected,rest,planes,budget):
        left=7-len(selected)
        if not left:
            yield selected,tuple(budget)
            return
        for i,v in enumerate(rest):
            if len(rest)-i<left: break
            remaining=[d-abs(x) for d,x in zip(budget,v)]
            if min(remaining)<0: continue
            if any(dot(v,p)==0 for p in planes): continue
            available=[w for w in rest[i+1:] if all(abs(x)<=d for x,d in zip(w,remaining))]
            yield from extend(selected+[v],available,planes+[cross(v,w) for w in selected],remaining)
    yield from extend([],directions,[],[width]*3)


def coefficients(vs):
    coeff=Counter()
    for mask in range(128):
        subset=[vs[i] for i in range(7) if mask>>i&1]
        t=tuple(sum(v[j] for v in subset) for j in range(3))
        coeff[t]+=(-1)**len(subset)
    return {k:a for k,a in coeff.items() if a}


def large():
    assert not list(systems(5))
    counts=Counter()
    stabilizers=0
    for vs,slack in systems(6):
        counts[sum(slack)]+=1
        assert sum(slack)<=1
        original=set(vs)
        for perm in permutations(range(3)):
            for signs in product((-1,1),repeat=3):
                image={tuple(s*v[j] for s,j in zip(signs,perm)) for v in vs}
                if all(w in original or tuple(-x for x in w) in original for w in image):
                    stabilizers+=1
        h=coefficients(vs)
        assert max(map(abs,h.values()))>1
        if sum(slack)==1:
            shifted={tuple(x+y for x,y in zip(k,slack)):a for k,a in h.items()}
            for sign in (-1,1):
                assert any(abs(h.get(k,0)+sign*shifted.get(k,0))>1 for k in h.keys()|shifted.keys())
    assert stabilizers==48*67
    print('symmetry orbits',stabilizers//48)
    print('span 5 has zero tuples; span 6 tuples by slack:',counts)


if __name__=='__main__':
    tiny();large()
