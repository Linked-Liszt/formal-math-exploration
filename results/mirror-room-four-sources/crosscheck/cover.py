"""Independent diameter-box placement census and unoriented-edge subset test."""
from collections import Counter
from itertools import combinations, product

# Encode a grid point as 1000*x+y. All coordinates in this finite search
# have magnitude below 50. Edge keys are sorted endpoint pairs.
axes = (1000, 1, -1000, -1)

def pack(p):
    return 1000*p[0]+p[1]

def man(p,q):
    return sum(abs(a-b) for a,b in zip(p,q))

def orbit(points):
    for a,b in product((-1,1), repeat=2):
        for swapped in (False,True):
            raw = [(a*x,b*y) for x,y in points]
            pts = [(y,x) for x,y in raw] if swapped else raw
            h,k=min(pts)
            yield tuple(sorted((x-h,y-k) for x,y in pts))

def placements(n):
    diam=n*(n-1)
    o=(0,0)
    candidates=[(x,y) for x in range(diam+1) for y in range(-diam,diam+1)
                if (x,y)>o and x+abs(y)<=diam]
    found=set()
    for rest in combinations(candidates,n-1):
        pts=(o,)+rest
        # Flood the <=n proximity graph. The lexicographic root is fixed.
        reach={o}
        for _ in rest:
            reach.update([p for p in rest if any(man(p,q)<=n for q in reach)])
            if len(reach)==n:
                found.add(min(orbit(pts)))
                break
            if len(reach)==1:break
    return found

def components(edges):
    groups={}
    for a,b in edges:
        s=groups.get(a,{a})
        t=groups.get(b,{b})
        if s is t:return None
        u=s|t
        for p in u:groups[p]=u
    return groups

def ed(a,b):
    return (min(a,b),max(a,b))

# A sector i is counterclockwise from ray i, numbered in eighth-turns.
# Individually compare each axial occupancy to its proposed graph direction.
fan_masks=[sum(1<<((i+j)%8) for j in range(k)) for i in range(8) for k in range(1,8)]
def fan_ok(p,arrows):
    for m in fan_masks:
        for i,d in enumerate(axes):
            cnt=((m>>(2*i))&1)+((m>>((2*i-1)%8))&1)
            if (cnt==2)!=((p,p+d) in arrows) or ((p+d,p) in arrows and cnt!=1):
                break
        else:return True
    return False

def possible(points,budget):
    src=set(map(pack,points))
    fixed={(p,p+d) for p in src for d in axes}
    stars={ed(*pair) for pair in fixed}
    if len(stars)!=4*len(src):return False
    roots=components(stars)
    if roots is None:return False
    nc=len({min(s) for s in roots.values()})
    if nc-1>budget:return False
    shell=set(roots)
    for _ in range(budget-1):
        shell|={p+d for p in shell for d in axes}
    options={ed(p,p+d) for p in shell for d in axes}-stars
    if nc-1==budget:
        # With no spare edges, each chosen edge must join two initial stars'
        # components and cannot introduce a new vertex.
        options={ (a,b) for a,b in options
                  if a in roots and b in roots and roots[a] is not roots[b] }
    for k in range(nc-1,budget+1):
        for addition in combinations(options,k):
            nodes=set(roots).union(*(set(e) for e in addition))
            if len(nodes)!=len(stars)+k+1:continue
            g=components([*stars,*addition])
            if g is None or len(next(iter(g.values())))!=len(nodes):continue
            for orient in product((0,1),repeat=k):
                directed=fixed|{e if bit else e[::-1] for bit,e in zip(orient,addition)}
                if all(fan_ok(p,directed) for p in nodes-src):return True
    return False

if __name__=='__main__':
    for n in (2,3,4):
        reps=placements(n)
        counts=Counter(possible(p,n-2) for p in reps)
        print(n,len(reps),counts,flush=True)
        assert counts=={False:{2:3,3:32,4:1912}[n]}
    assert possible(((0,0),(2,0)),1)
