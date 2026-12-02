"""Exhaust order types with the necessary inter-rank lag inequalities.
Positive answers are relaxations. Negative answers are exact exclusions.
Use Python 3.9+. Standard library; DFS keeps only its current branch.
"""
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations
from math import gcd
from sys import argv


def cut(rays, normal, label):
    # Rays generate a full-dimensional pointed cone (initially the orthant).
    # A strict cut is feasible iff a ray has positive dot product. In the
    # closure, new extreme rays are precisely intersections with 2-faces.
    pos, neg, zero = [], [], []
    for ray, mask in rays:
        val = sum(x*y for x,y in zip(ray,normal))
        if val == 0:
            zero.append((ray, mask | label))
        elif val > 0:
            pos.append((ray, mask, val))
        else:
            neg.append((ray, mask, val))
    if not pos:
        return ()
    if not neg:
        return rays
    result = zero + [(ray,mask) for ray,mask,_ in pos]
    for a, ma, va in pos:
        for b, mb, vb in neg:
            common = ma & mb
            if common.bit_count() < len(a)-2:
                continue
            # The smallest face containing both rays is determined by all
            # common tight inequalities; an edge has no third extreme ray.
            if any(mc & common == common and c != a and c != b for c,mc in rays):
                continue
            v = tuple(va*y-vb*x for x,y in zip(a,b))
            g = gcd(*v)
            result.append((tuple(x//g for x in v), common | label))
    return result


def possible(n, r, k):
    dim = n-1
    forms = [tuple(int(i <= t < j) for t in range(dim)) for i,j in combinations(range(n),2)]
    rays = [(tuple(int(t==j) for t in range(dim)), (1<<dim)-1-(1<<j)) for j in range(dim)]
    containers = [set(j for j,v in enumerate(forms) if all(a <= b for a,b in zip(u,v))) for u in forms]
    @lru_cache(None)
    def normal(large, small, skip):
        q = r**skip
        return tuple(q.denominator*a-q.numerator*b for a,b in zip(forms[large], forms[small]))
    def search(order, rays, left):
        if len(order) == k:
            return True
        # An omitted edge does not have to lie in any chosen bin. The next
        # edge must be smaller than every previously chosen witness.
        for e in left:
            later = [f for f in left if f not in containers[e]]
            if len(order)+1+len(later) < k:
                continue
            child = rays
            m = len(order)
            for skip, big in enumerate(reversed(order)):
                child = cut(child, normal(big,e,skip), 1 << (dim+m*m+skip))
                if not child:
                    break
            if child and search(order+[e], child, later):
                return True
        return False
    return search([], rays, list(range(len(forms))))


if __name__ == '__main__':
    n, r, k = int(argv[1]), F(argv[2]), int(argv[3])
    print(n, r, k, possible(n,r,k))
