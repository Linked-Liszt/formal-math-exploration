"""Decide which induced square-grid embeddings admit an assembly.

Grid unit = four tile units. Directions at a vertex run counterclockwise.
Quadrant i lies between spokes i and i+1. For a used spoke a wing fixes
which incident grid cell houses its connector. Memory <100 MB at n<=8.
"""
from itertools import product
from collections import defaultdict

DIR = ((1,0),(0,1),(-1,0),(0,-1))
def add(p,d):
    return p[0]+d[0],p[1]+d[1]

def canonical(points):
    shapes=[]
    for swap,s,t in product(range(2),(-1,1),(-1,1)):
        image=[(s*p[swap],t*p[1-swap]) for p in points]
        u,v=min(image)
        shapes.append(tuple(sorted((x-u,y-v) for x,y in image)))
    return min(shapes)

def options(points):
    """Generate compatible site choices, stopping early if the caller does."""
    sites=set(points)
    local={}
    for p in sites:
        used={i for i,d in enumerate(DIR) if add(p,d) in sites}
        local[p]=[]
        for bits in product((0,1),repeat=4):
            # bit 1 sends wing to counterclockwise quadrant, 0 clockwise.
            quadrants=[(i-1+b)%4 for i,b in enumerate(bits)]
            cells={}
            needs=set()
            for j in range(4):
                wings=[i for i in range(4) if quadrants[i]==j]
                incoming=used.intersection(wings)
                if len(incoming)>1 or (len(wings)==2 and not incoming):
                    break
                if incoming:
                    i,=incoming
                    other=add(p,DIR[i])
                    edge=tuple(sorted((p,other)))
                    # doubled coordinates for the cell centre
                    cell=add(add((2*p[0],2*p[1]),DIR[j]),DIR[(j+1)%4])
                    cells[cell]=edge
                    if len(wings)==1:
                        needs.add(edge)
            else:
                local[p].append((bits,cells,needs))
    order=sorted(sites,key=lambda p:(len(local[p]),p))
    def visit(k,occupied,destinations,demands,chosen):
        if k==len(order):
            yield dict(chosen)
            return
        p=order[k]
        for bits,cells,needs in local[p]:
            if needs & demands: continue
            if any(occupied.get(c,e)!=e or destinations.get(e,c)!=c
                   for c,e in cells.items()): continue
            yield from visit(k+1,occupied|cells,destinations|{e:c for c,e in cells.items()},
                             demands|needs,chosen+[(p,bits)])
    yield from visit(0,{},{},set(),[])

def tiles_of(choices):
    tris=set()
    requests=defaultdict(list)
    addtri=lambda *v: tris.add(tuple(sorted(v)))
    for p,bits in choices.items():
        s=(4*p[0],4*p[1])
        quads=[(i-1+b)%4 for i,b in enumerate(bits)]
        for i,d in enumerate(DIR):
            c=add(s,d)
            q=add(c,d)
            left=(-d[1],d[0])
            side=left if bits[i] else (-left[0],-left[1])
            for sign in (-1,1):
                addtri(s,c,add(c,(sign*left[0],sign*left[1])))
            b=add(c,side)
            addtri(c,q,b)
            if add(p,d) in choices:
                requests[q].append((side,b,quads.count(quads[i])==1))
    for q,ends in requests.items():
        (side,b,need),(side2,b2,need2)=ends
        assert side==side2 and not (need and need2)
        c=add(q,side)
        addtri(q,c,b)
        addtri(q,c,b2)
        addtri(c,add(c,side),b2 if need2 else b)
    return tris

def census(limit=7,check=None):
    shapes={((0,0),)}
    for n in range(1,limit+1):
        good=[]
        for s in sorted(shapes):
            choice=next(options(s),None)
            if choice is not None:
                if check:check(s,choice)
                good.append(s)
        trees=sum(sum(add(p,d) in s for p in s for d in DIR)==2*(n-1) for s in good)
        yield n,len(shapes),len(good),trees
        if n<limit:
            shapes={canonical((*s,q)) for s in shapes for p in s for d in DIR
                    if (q:=add(p,d)) not in s}

def realize_graph(adjacency):
    """Return (label -> grid site, wing choices), or None for a non-assembly graph.

    Input is a nonempty finite simple undirected graph as a dict of neighbour sets.
    """
    if not adjacency:return None
    for v,neighbours in adjacency.items():
        if v in neighbours or len(neighbours)>4:return None
        if any(w not in adjacency or v not in adjacency[w] for w in neighbours):return None
    root=next(iter(adjacency))
    order=[root]
    parent={root:None}
    for v in order:
        for w in adjacency[v]:
            if w not in parent:
                parent[w]=v
                order.append(w)
    if len(order)!=len(adjacency):return None
    def place(k,sites):
        if k==len(order):
            choices=next(options(tuple(sites.values())),None)
            return (sites,choices) if choices is not None else None
        v=order[k]
        for d in DIR[:1] if k==1 else DIR:
            p=add(sites[parent[v]],d)
            if p in sites.values():continue
            if any((abs(p[0]-q[0])+abs(p[1]-q[1])==1)!=(w in adjacency[v])
                   for w,q in sites.items()):continue
            result=place(k+1,sites|{v:p})
            if result is not None:return result
        return None
    return place(1,{root:(0,0)})
