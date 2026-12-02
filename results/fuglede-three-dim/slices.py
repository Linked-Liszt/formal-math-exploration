"""Planar slice search after normalizing a noncollinear triangle. Python 3."""
from itertools import combinations, product
from functools import cache

P = 13
TRI = ((0, 0), (0, 1), (1, 0))

@cache
def slope(u, v):
    x = (u[0] - v[0]) % P
    return (u[1] - v[1]) * pow(x, -1, P) % P if x else P

def cases(k, n, line_bound):
    """All k-slopes masks that contain the three triangle slopes."""
    fixed = {0, P - 1, P}
    for extra in combinations(range(1, P-1), k-3):
        mask = fixed.union(extra)
        points = [u for u in product(range(P), repeat=2) if u not in TRI
                  and all(slope(u, v) in mask for v in TRI)]
        yield mask, points

def search(k, n, line_bound):
    def extend(base, cand):
        if len(base) == n:
            return base
        for i, u in enumerate(cand):
            if len(base) + len(cand) - i < n:
                break
            slopes = [slope(u,v) for v in base]
            if any(slopes.count(s) >= line_bound for s in set(slopes)):
                continue
            more = [v for v in cand[i+1:] if slope(u,v) in mask]
            found = extend(base + (u,), more)
            if found:
                return found
    for mask, cand in cases(k,n,line_bound):
        found = extend(TRI, cand)
        if found:
            return found

if __name__ == '__main__':
    import sys
    print(search(*map(int,sys.argv[1:])))
