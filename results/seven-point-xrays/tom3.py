"""Enumerate possible bounding-box widths of seven general-position lattice directions."""
from itertools import combinations,product
from math import gcd


def triple(a,b,c):
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))


def systems(width):
    # In each coordinate at most two of the seven entries vanish.
    limit=width-4
    opts=[q for q in product(range(-limit,limit+1),repeat=3)
          if q>(0,0,0) and gcd(*q)==1]
    opts.sort(key=lambda q:sum(map(abs,q)))

    def extend(chosen,available,sums,zeros):
        need=7-len(chosen)
        if not need:
            yield chosen
            return
        for j,v in enumerate(available):
            if len(available)-j<need: break
            nz=[a+(b==0) for a,b in zip(zeros,v)]
            ns=[a+abs(b) for a,b in zip(sums,v)]
            if any(z>2 or s+max(0,need-1-(2-z))>width for s,z in zip(ns,nz)): continue
            rem=[w for w in available[j+1:] if all(triple(u,v,w) for u in chosen)]
            yield from extend(chosen+[v],rem,ns,nz)
    return extend([],opts,[0]*3,[0]*3)


if __name__=='__main__':
    for d in (5,6,7):
        v=next(systems(d),None)
        print(d,v,flush=True)
        if v: break
