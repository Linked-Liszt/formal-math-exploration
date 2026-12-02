"""Compact lattice-convex specimens. Coordinates are planar integer pairs. Polygon vertices must be distinct. Forward counts cost O(number of vertices)."""
from itertools import permutations
from math import gcd
if __package__:
    from .lattice import integer, _flag
else:
    from lattice import integer, _flag


def _cross(u,v):
    return u[0]*v[1]-u[1]*v[0]


def _sub(p,q):
    return p[0]-q[0],p[1]-q[1]


def site(q):
    try:
        q = tuple(q)
    except TypeError as err:
        raise ValueError("expected a pair of integer coordinates") from err
    if len(q) != 2 or any(isinstance(x, bool) for x in q):
        raise ValueError('expected a pair of integer coordinates')
    return tuple(integer(x) for x in q)


class Specimen:
    def __init__(self,vertices,deleted):
        self.deleted=frozenset(map(site,deleted))
        vertices=list(map(site,vertices))
        vertex_set=set(vertices)
        if len(vertex_set)!=len(vertices):
            raise ValueError('vertices must be distinct')
        self.facets=[]
        for a,b in permutations(vertex_set,2):
            edge=_sub(b,a)
            if all(_cross(edge,_sub(q,a))>0 for q in vertex_set-{a,b}):
                self.facets.append((a,edge))
        if (len(vertex_set)<3 or {a for a,_ in self.facets}!=vertex_set
                or not self.deleted<=vertex_set):
            raise ValueError('vertices must be distinct extreme points of a polygon')

    def contains(self,q):
        q=site(q)
        return q not in self.deleted and all(_cross(e,_sub(q,a))>=0 for a,e in self.facets)

    def count(self,p,u,ray=False):
        """Integer sites of the specimen on p + real*u (or the closed forward ray)."""
        ray = _flag(ray, "ray")
        p,u=site(p),site(u)
        d=gcd(*u)
        if not d: raise ValueError('nonzero direction required')
        u=(u[0]//d,u[1]//d)
        lo,hi=0 if ray else None,None
        for a,e in self.facets:
            slope=_cross(e,u)
            rhs=-_cross(e,_sub(p,a))
            if slope==0:
                if rhs>0: return 0
            elif slope>0:
                bound=-((-rhs)//slope)
                lo=bound if lo is None else max(lo,bound)
            else:
                bound=rhs//slope
                hi=bound if hi is None else min(hi,bound)
        if lo is None or hi is None or lo>hi: return 0
        included=hi-lo+1
        for v in self.deleted:
            off=_sub(v,p)
            if _cross(u,off)==0 and (not ray or u[0]*off[0]+u[1]*off[1]>=0):
                included-=1
        return included


def pair(witness):
    r,b=witness['red'],witness['blue']
    return Specimen(r+b,b),Specimen(r+b,r)


def prescribed_triple(sources):
    """Return integer vertex lists specifying a collision at this prescribed triple."""
    pts=list(map(site,sources))
    if len(pts)!=3:
        raise ValueError('three planar integer points required')
    p,q,r=pts
    u,v=_sub(q,p),_sub(r,p)
    if not _cross(u,v): raise ValueError('noncollinear triple required')
    def mapped(color):
        return [(p[0]+x*u[0]+y*v[0],p[1]+x*u[1]+y*v[1]) for x,y in color]
    return dict(sources=pts,red=mapped([(15,18),(40,45),(7,8)]),
                blue=mapped([(10,12),(8,9),(105,120)]))
