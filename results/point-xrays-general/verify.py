"""Validate compact vertex deletions by integer supporting lines and ray incidence."""
from itertools import combinations
from math import gcd
import json
from pathlib import Path
import sys


def area(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def verify(witness):
    red, blue, sources = ([tuple(p) for p in witness[k]] for k in ('red', 'blue', 'sources'))
    vertices = red + blue
    points = vertices + sources
    if not red or not sources or any(len(p) != 2 or any(type(x) is not int for x in p) for p in points):
        raise ValueError('nonempty colors, sources, and integer coordinates required')
    if len(set(points)) != len(points) or len(red) != len(blue) or len(vertices) < 3:
        raise ValueError('invalid or repeated vertices/sources')
    for a in vertices:
        if not any(all(area(a,b,c)>0 for c in vertices if c not in (a,b))
                   for b in vertices if a != b):
            raise ValueError('vertex lacks a strictly supporting edge')
    for p,q in combinations(sources,2):
        sides = [area(p,q,v) for v in vertices]
        if min(sides) <= 0 <= max(sides):
            raise ValueError('joining line hits polygon')
    for p in sources:
        for a in vertices:
            def same_ray(b):
                dot = sum((a[i]-p[i])*(b[i]-p[i]) for i in range(2))
                return area(p,a,b) == 0 and dot > 0
            if sum(map(same_ray,red)) != sum(map(same_ray,blue)):
                raise ValueError('unequal ray counts')
    return True


def full_ray_counts(w):
    """Independent forward calculation in FLINT, including all common lattice sites."""
    from flint import fmpz
    red, blue, sources = ([tuple(map(fmpz,p)) for p in w[k]]
                           for k in ('red','blue','sources'))
    verts=red+blue
    edges=[(a,b) for a in verts for b in verts if a!=b and
           all(area(a,b,v)>=0 for v in verts)]
    for p in sources:
        for v in verts:
            dx,dy=v[0]-p[0],v[1]-p[1]
            g=gcd(dx,dy)
            u=(dx//g,dy//g)
            lo,hi=0,None
            for a,b in edges:
                k=(b[0]-a[0])*u[1]-(b[1]-a[1])*u[0]
                n=area(a,b,p)
                if k>0: lo=max(lo,-(n//k))
                elif k<0:
                    ub=n//(-k)
                    hi=ub if hi is None else min(hi,ub)
                elif n<0: raise ValueError('inconsistent parallel facet')
            if hi is None or hi<lo: raise ValueError('empty affected ray')
            def count(deleted):
                return hi-lo+1-sum(area(p,v,q)==0 and
                    (q[0]-p[0])*dx+(q[1]-p[1])*dy>0 for q in deleted)
            if count(red)!=count(blue) or count(red)<=0:
                raise ValueError('full-count disagreement')


if __name__ == '__main__':
    sys.set_int_max_str_digits(0)
    paths = list(map(Path,sys.argv[1:])) or sorted(Path(__file__).parent.glob('witness-*.json'))
    for path in paths:
        w=json.loads(path.read_text())
        verify(w)
        full_ray_counts(w)
        from chow import balanced
        if not balanced(w): raise ValueError('dual-pencil criterion failed')
        print(path.name, 'verified')
