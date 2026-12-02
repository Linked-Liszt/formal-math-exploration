"""Exact planar pencil test, with affine changes of coordinates and profile centering."""
from itertools import combinations, product
from functools import lru_cache
from math import prod


@lru_cache(None)
def projectivities(p):
    """Projective transformations of slopes 0,...,p-1,infinity (=p)."""
    def act(a,b,c,d,s):
        u,v = (a,c) if s==p else (a*s+b,c*s+d)
        return u*pow(v,-1,p)%p if v%p else p
    return [tuple(act(a,b,c,d,s) for s in range(p+1))
            for a,b,c,d in product(range(p),repeat=4)
            if (a*d-b*c)%p and next(x for x in (a,b,c,d) if x)==1]


def masks(p,k):
    """Exact good masks of size k up to PGL, with infinity good."""
    todo=set(combinations(range(p+1),k))
    while todo:
        seed=min(todo)
        orbit={tuple(sorted(g[i] for i in seed)) for g in projectivities(p)}
        todo-=orbit
        yield min(s for s in orbit if p in s)


def cap_exists(p,mask,n):
    """Search triangles normalized up to translation and scalar, preserving slopes."""
    def direction(a,b):
        dx=(a[0]-b[0])%p
        return (a[1]-b[1])*pow(dx,-1,p)%p if dx else p
    pts=list(product(range(p),repeat=2))
    slopes=[[direction(a,b) for b in pts] for a in pts]
    def extend(base,available):
        if len(base)==n:return True
        for i,w in enumerate(available):
            if len(base)+len(available)-i<n:break
            used=[slopes[w][b] for b in base]
            if len(used)!=len(set(used)):continue
            if extend(base+[w],[v for v in available[i+1:] if slopes[w][v] in mask]):
                return True
        return False
    # Take any secant, move its start to zero, scale its vector to (1,s) or (0,1).
    for s in mask:
        w=1 if s==p else p+s
        if extend([0,w],[v for v in range(1,p*p) if v!=w and
                          slopes[v][0] in mask and slopes[v][w] in mask]):
            return True
    return False


def translated(c,h,p):
    from math import comb
    return tuple(sum(c[j]*comb(j,i)*pow(h,j-i,p) for j in range(i,len(c)))%p
                 for i in range(len(c)))


def profile_list(p,d,h,centered_path):
    result=[]
    for line in centered_path.read_text().splitlines():
        coeff=tuple(map(int,line.split()))
        if len(coeff)-1>d:continue
        if max(sum(a*pow(t,i,p) for i,a in enumerate(coeff))%p for t in range(p))>h:continue
        result.append(coeff)
    return result


def projection(p,good,h,centered_path):
    """Return a projected multiset, or None after exhausting this exact mask."""
    bad=[s for s in range(p) if s not in good]
    L=len(bad)
    # Plane size p already forces two layers; profiles here have h<p.
    maxd=L-2
    if maxd<=0:return None
    centered=profile_list(p,maxd,h,centered_path)
    def pad(c): return c+(0,)*(maxd+1-len(c))
    anchored=[pad(c) for c in centered]
    if not anchored:return None
    free=[pad(translated(c,t,p)) for c in centered for t in range(p)]
    weights=[pow(prod(s-t for t in bad if s!=t)%p,-1,p) for s in bad]
    @lru_cache(None)
    def lagrange(indices):
        nodes=[bad[i] for i in indices]
        return [[weights[i]*prod((s-b)*pow((a-b)%p,-1,p) for b in nodes if b!=a)
                 *pow(weights[k],-1,p)%p for a,k in zip(nodes,indices)]
                for i,s in enumerate(bad)]
    def descend(j,lists):
        if any(not options for options in lists):return None
        if j==0:
            for cols in product(*lists):
                if (sum(c[0] for c in cols)-2*(L-1))%p:continue
                profiles=[[sum(a*pow(t,i,p) for i,a in enumerate(c))%p
                           for t in range(p)] for c in cols]
                f=tuple((sum(row[(y-s*x)%p] for row,s in zip(profiles,bad))-2*(L-1))
                        for x,y in product(range(p),repeat=2))
                if all(v in (0,p,2*p) for v in f):
                    return tuple(v//p for v in f)
            return None
        groups=[]
        for cs in lists:
            parts={}
            for c in cs:parts.setdefault(c[j],[]).append(c)
            groups.append(parts)
        indices=tuple(sorted(range(L),key=lambda i:len(groups[i]))[:L-j-1])
        mat=lagrange(indices)
        for values in product(*(groups[i] for i in indices)):
            reduced=[]
            for row,g in zip(mat,groups):
                q=sum(a*b for a,b in zip(row,values))%p
                if q not in g:break
                reduced.append(g[q])
            else:
                result=descend(j-1,reduced)
                if result is not None:return result
        return None
    return descend(maxd,[anchored,anchored]+[free]*(L-2))
