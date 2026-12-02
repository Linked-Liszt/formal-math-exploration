"""Exact labelled counts. A literal edge recursion and its symmetry-compressed version."""
from collections import Counter
from itertools import combinations
from math import comb, factorial, prod

def closed(n):
    """Multiply the cycle-index sum by the rooted-forest extension count."""
    def types(left, least, parts):
        yield parts
        for k in range(least, left+1, 2):
            yield from types(left-k, k, parts+(k,))
    total = 0
    for parts in types(n,3,()):
        m = sum(parts)
        if not m:
            continue
        sym = prod((2*k)**r*factorial(r) for k,r in Counter(parts).items())
        cycles = factorial(n)//(factorial(n-m)*sym)
        forests = 1 if n == m else m*n**(n-m-1)
        total += cycles*forests
    return total

def component_counts(n):
    connected, all_graphs = [0]*(n+1), [1]
    for v in range(1,n+1):
        for k in range(3,v+1,2):
            forests = 1 if k == v else k*v**(v-k-1)
            connected[v] += comb(v,k)*(factorial(k-1)//2)*forests
        all_graphs.append(sum(comb(v-1,k-1)*connected[k]*all_graphs[v-k]
                              for k in range(3,v+1)))
    return all_graphs

def literal(n):
    """Exact incremental Gaussian elimination mod 3, over increasing edge lists."""
    edges = []
    for i,j in combinations(range(n),2):
        row = [0]*n
        row[i] = row[j] = 1
        edges.append(row)
    basis = [None]*n
    def extend(start,left):
        if left == 0:
            return 1
        total = 0
        for k in range(start,len(edges)-left+1):
            row = edges[k].copy()
            for i in range(n):
                if row[i] == 0:
                    continue
                if basis[i] is None:
                    basis[i] = [(v*row[i])%3 for v in row]
                    total += extend(k+1,left-1)
                    basis[i] = None
                    break
                scale = row[i]
                for j in range(i,n):
                    row[j] = (row[j]-scale*basis[i][j])%3
        return total
    return extend(0,n)

def edge_brute(n):
    """Try every rank-increasing next edge, weighted by identical kernel types."""
    states = Counter({((0,1),)*n:1})
    for _ in range(n):
        after = Counter()
        for state, ways in states.items():
            def push(drop, component, weight):
                if weight:
                    parts = [p for i,p in enumerate(state) if i not in drop]
                    after[tuple(sorted(parts+[component]))] += ways*weight
            for i,(a,b) in enumerate(state):
                # (-1,b) stores b vertices already forced to zero.
                if a >= 0:
                    push((i,),(-1,a+b),comb(a,2)+comb(b,2))
                for j in range(i):
                    c,d = state[j]
                    if c < 0 and a < 0:
                        continue
                    if c < 0:
                        push((i,j),(-1,d+a+b),d*(a+b))
                    else:
                        # Opposite signs across the new edge.
                        push((i,j),tuple(sorted((a+d,b+c))),a*c+b*d)
                        push((i,j),tuple(sorted((a+c,b+d))),a*d+b*c)
        states = after
    count, rem = divmod(sum(states.values()),factorial(n))
    assert rem == 0
    return count

def run():
    # Dusad Table 3: unordered pair of triangles, all other edges form a forest.
    triangles = comb(16,3)*comb(13,3)//2 * (6*16**9)
    assert triangles == 33018334182113280
    # Independent component-size sum: distinguish the triangle component
    # containing the least label, with exactly one triangular cycle in each part.
    def triangular(v):
        return comb(v,3) * (1 if v == 3 else 3*v**(v-4))
    assert triangles == sum(comb(15,v-1)*triangular(v)*triangular(16-v)
                            for v in range(3,14))
    print('16 points, cycle type (3,3):', triangles)
    counts = component_counts(64)
    for n in [1,2,4,8,16,32,64]:
        assert closed(n) == counts[n]
        if n <= 16:
            assert edge_brute(n) == counts[n]
        if n in (4,8):
            assert literal(n) == counts[n]
        print(n, counts[n], '/', comb(comb(n,2),n))
if __name__ == '__main__':
    run()
