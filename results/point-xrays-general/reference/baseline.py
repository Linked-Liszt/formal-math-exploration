"""Lift six finite equiangular directions to the *prescribed* lattice baseline.
The projective routines accept rational columns and abscissas. Prescribed sources are integer pairs.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, count
from math import ceil, gcd, lcm
from sympy import Dummy, Expr, Matrix, Poly, minpoly, simplify
from operator import index
from sympy.polys.polyerrors import BasePolynomialError


def _rational(value, name):
    try:
        if not isinstance(value, Expr):
            if hasattr(value, "numerator") and hasattr(value, "denominator"):
                return Q(index(value.numerator), index(value.denominator))
            return Q(value)
        expr = simplify(value)
        if expr.is_Rational:
            return Q(expr)
        t = Dummy()
        poly = Poly(minpoly(expr, t), t)
        if poly.degree() == 1:
            return Q(-poly.TC()/poly.LC())
    except (ValueError, TypeError, ZeroDivisionError, OverflowError, NotImplementedError, BasePolynomialError) as err:
        raise ValueError(f"{name} requires a rational value") from err
    raise ValueError(f"{name} requires a rational value")


def projective_frame(columns):
    columns = [[_rational(x, "column") for x in col] for col in columns]
    a,b,c = map(Matrix,columns)
    M = a.row_join(b)
    return M * Matrix.diag(*(M.inv()*c))


H = [(1,0),(-3,1),(-1,1),(0,1),(1,1),(3,1)]


def transforms(ts):
    ts = tuple(_rational(t, "abscissa") for t in ts)
    targets = [(t,1) for t in ts]
    dst = projective_frame(targets[:3])
    for src in permutations(H,3):
        T = dst * projective_frame(src).inv()
        images = [T*Matrix(p) for p in H]
        finite = {Q(x,y) for x,y in images if y}
        if set(ts) <= finite and len(finite) == 6:
            yield T


def _parallel_template(T):
    for k in count(2):
        groups = []
        for x,y in [(Q(k),Q(1)),(Q(-k),Q(1))]:
            orbit = []
            for _ in range(6):
                orbit.append(tuple(map(Q,T*Matrix([x,y]))))
                x,y = (x-3*y)/2,(x+y)/2
            groups.append(orbit)
        sites = sum(groups,[])
        if len({y for x,y in sites}) == 12:
            den = lcm(*(z.denominator for p in sites for z in p))
            return [(int(x*den),int(y*den)) for x,y in sites]


def prescribed(sources):
    sources = [tuple(_rational(v, "source coordinate") for v in p) for p in sources]
    if any(len(p) != 2 or any(v.denominator != 1 for v in p) for p in sources):
        raise ValueError("sources require pairs of integer coordinates")
    sources = [tuple(int(v) for v in p) for p in sources]
    a,b = sources[:2]
    dx,dy = b[0]-a[0],b[1]-a[1]
    g = gcd(dx,dy)
    e,f = dx//g,dy//g
    ts = [(p[0]-a[0])//e if e else (p[1]-a[1])//f for p in sources]
    T = next(transforms(ts),None)
    if T is None:
        positions=sorted(ts)
        mid=Q(positions[0]+positions[-1],2)
        g=(positions[-1]-mid)/3
        shape=[-3,-1,0,1,3] if len(ts)==5 else [-3,-1,1,3]
        if positions!=[mid+g*i for i in shape]:
            return None
        groups=_exceptional_line(g,mid)
        if groups is None:
            return None
        def embed(group):
            return [(a[0]+e*x-f*y,a[1]+f*x+e*y) for x,y in group]
        return dict(red=embed(groups[0]),blue=embed(groups[1]),sources=sources)
    sites = _parallel_template(T)
    heights = [y for x,y in sites]
    A = lcm(*(abs(v-w) for v,w in combinations(heights,2)))
    # Try cheap small translations first. The final translation always works.
    bottom = min(heights)
    for t in range(1-bottom,51-bottom):
        levels = [y+t for y in heights]
        if all(gcd(i,j)==1 for i,j in combinations(levels,2)):
            scale = 1
            break
    else:
        scale = A
        levels = [1+A*(y-bottom) for y in heights]
    residue, modulus = 0,1
    for (x,_),d in zip(sites,levels):
        residue += modulus*(((-scale*x-residue)*pow(modulus,-1,d)) % d)
        modulus *= d
    points = []
    for (x,_),d in zip(sites,levels):
        X,Y = (scale*x+residue)//d,modulus//d
        points.append((a[0]+X*e-Y*f,a[1]+X*f+Y*e))
    return dict(sources=sources,red=points[:6],blue=points[6:])


def _exceptional_line(g,mid=0):
    """Exact lattice dodecagon decision, including the omitted-axis quartets."""
    widths = ((m,j) for m in range(1,ceil(g)) for j in range(1,ceil(2*g)))
    for m,j in widths:
        divider=2*g*(3*g-m)-j*(3*g+m)
        if divider<=0:
            continue
        n,rem=divmod(g*m*(6*g+j),divider)
        if rem or n<=m:
            continue
        L,V=Q(m*n,n-m),Q(n+m,n-m)
        if L>=g:
            continue
        groups=[]
        for start in (L,-L):
            x,y=start,Q(1)
            pts=[]
            for _ in range(6):
                pts.append((x,V+y))
                x,y=(x-3*g*y)/2,(x/g+y)/2
            groups.append(pts)
        sites=sum(groups,[])
        sites=[(x+mid*y,y) for x,y in sites]
        den=lcm(*(t.denominator for p in sites for t in p))
        levels=[(int(den*x),int(den*y)) for x,y in sites]
        residue,period=0,1
        for x,y in levels:
            f=gcd(period,y)
            if (-x-residue)%f:
                break
            step=y//f
            residue+=period*(((-x-residue)//f*pow(period//f,-1,step))%step)
            period*=step
        else:
            pts=[((residue+x)//y,period//y) for x,y in levels]
            return pts[:6],pts[6:]
    return None
