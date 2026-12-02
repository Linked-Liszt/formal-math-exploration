"""Classify the first nonempty post-room side layer by lossless shortest-path backtracking."""
from collections import Counter
from itertools import product
from posts import shortest_walks
from verify import from_loops,primitive_edges,audit_tiles

def orbit(path,sources):
    images=[]
    for swap,a,b in product(range(2),(-1,1),(-1,1)):
        for root in sources:
            # Canonicalize the vertex set of sources AND the ordered polygon.
            def transform(p):
                return a*(p[swap]-root[swap]),b*(p[1-swap]-root[1-swap])
            pts=list(map(transform,path))
            k=pts.index(min(pts))
            cycle=pts[k:]+pts[:k]
            images.append((tuple(sorted(map(transform,sources))),
                           min(tuple(cycle),tuple(cycle[:1]+cycle[:0:-1]))))
    return min(images)

def census():
    seen=set()
    for u in range(2,9,2):
        for v in range(0,u+1,2):
            for path in shortest_walks(10,(u,v)):
                if len(path)!=10 or len(set(path))!=10:continue
                # Primitive tiling edges cannot cross except at a shared grid vertex.
                # Test all intermediate vertices too, including side midpoints.
                try:edges=primitive_edges([path])
                except AssertionError:continue
                border={p for e in edges for p in e}
                if len(border)!=len(edges):continue
                ts=from_loops([path])
                interior={p for t in ts for p in t}-border
                sources={p for p in interior if p[0]%2==p[1]%2==0}
                posts=interior-sources
                assert {(0,0),(u,v)}<=sources
                assert audit_tiles(ts,posts=posts,loops=[path])[:2]==(len(sources),10)
                seen.add(((len(sources),len(posts)),orbit(path,sources)))
    return Counter(n for n,_ in seen)
if __name__=='__main__':print(census())
