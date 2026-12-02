"""Finite cover for Section 10 Q2. Each transition is one maximal side. See PROOF.md."""
from collections import deque
from functools import lru_cache

def shortest_walks(cap, pair):
    points=((0,0),pair)
    # both axes have span <=cap, endpoints of any side in box below.
    @lru_cache(None)
    def steps(p):
        x,y=p
        edges=[]
        for dx in (-1,0,1):
            for dy in (-1,0,1):
                if not(dx or dy) or (dx and dy and (x+y)%2): continue
                for k in (1,2):
                    xx,yy=x+k*dx,y+k*dy
                    if (xx,yy) in points: break
                    if not (pair[0]+1-cap<=xx<=cap-1 and pair[1]+1-cap<=yy<=cap-1): break
                    # crossing positive horizontal ray at source y with half-open convention
                    mask=0
                    for j,(a,b) in enumerate(points):
                        if (y>b)!=(yy>b) and (x-a+(b-y)*dx*dy)>0: mask|=1<<j
                    edges.append(((xx,yy),mask))
                    if xx%2 or yy%2: break
        return edges
    # negative-x ray from origin crosses a side; some primitive endpoint at y=0, x<0.
    # if flat there, an endpoint within one step.
    roots={(x,y) for x in range(pair[0]+1-cap,1) for y in (-1,0,1)}-set(points)
    def turn(a,b,c):
        return (a[0]-b[0])*(c[1]-b[1])!=(a[1]-b[1])*(c[0]-b[0])
    for start in sorted(roots):
        for first,flip in steps(start):
            initial=(start,first,flip)
            parents={initial:[]}
            depth={initial:1}
            queue=deque([initial])
            def prefixes(state):
                if state==initial:
                    yield [start,first]
                else:
                    for previous in parents[state]:
                        for path in prefixes(previous):yield path+[state[1]]
            while queue:
                state=queue.popleft()
                prev,p,m=state
                d=depth[state]
                if d>=cap:continue
                for q,f in steps(p):
                    if not turn(prev,p,q): continue
                    if max(abs(q[0]-start[0]),abs(q[1]-start[1]))>2*(cap-d-1): continue
                    k=p,q,m^f
                    if q==start and k[2]==3 and turn(p,q,first):
                        yield from prefixes(state)
                    if k not in depth:
                        depth[k]=d+1
                        parents[k]=[]
                        queue.append(k)
                    if depth[k]==d+1:parents[k].append(state)

def search(cap,pair):
    return next(shortest_walks(cap,pair),None)
