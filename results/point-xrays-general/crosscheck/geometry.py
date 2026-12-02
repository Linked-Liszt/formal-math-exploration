"""Exact referee checks. Author routines only supply inputs to the tests."""
import json
import sys
from collections import Counter
from itertools import combinations, product
from math import gcd
from pathlib import Path

R = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(R / 'reference'), str(R)]
from criteria import decide
from family import generate


def det(p, q, r):
    return (q[0]-p[0])*(r[1]-p[1])-(r[0]-p[0])*(q[1]-p[1])


def hull(points):
    def chain(ordered):
        out = []
        for v in ordered:
            while len(out)>=2 and det(*out[-2:],v)<=0:
                out.pop()
            out.append(v)
        return out[:-1]
    seq = sorted(set(points))
    return chain(seq) + chain(reversed(seq))


def edges(poly):
    return zip(poly, poly[1:]+poly[:1])


def scan(sites,p,oriented):
    result = Counter()
    for v in sites:
        delta = tuple(b-a for a,b in zip(p,v))
        g = gcd(*delta)
        assert g
        d = tuple(x//g for x in delta)
        result[d if oriented else max(d,tuple(-x for x in d))] += 1
    return result


def pick(poly):
    twice_area = sum(p[0]*q[1]-p[1]*q[0] for p,q in edges(poly))
    boundary = sum(gcd(q[0]-p[0],q[1]-p[1]) for p,q in edges(poly))
    return (twice_area+boundary)//2+1


def check(w, enumerate_sites=False):
    red,blue,src = [list(map(tuple,w[k])) for k in ('red','blue','sources')]
    assert all(len(p)==2 and all(type(x) is int for x in p) for p in red+blue+src)
    assert len(set(red+blue+src)) == len(red+blue+src) and red and blue and src
    poly = hull(red+blue)
    assert len(poly)==len(red+blue)
    for p,q in combinations(src,2):
        signs = {det(p,q,v)>0 for v in poly}
        assert len(signs)==1 and all(det(p,q,v) for v in poly)
    # Exact compact convexity check: at each removed vertex the sum of
    # the two incident inward integer facet slacks is zero only there.
    # Requiring sum >= 1 deletes exactly that site from the filled polygon.
    for i,v in enumerate(poly):
        a,b = poly[i-1],poly[(i+1)%len(poly)]
        assert all(det(a,v,t)+det(v,b,t)>=1 for t in poly if t!=v)
    groups = red,blue
    if enumerate_sites:
        filled = set()
        for q in product(*(range(min(z),max(z)+1) for z in zip(*poly))):
            if all(det(a,b,q)>=0 for a,b in edges(poly)):
                filled.add(q)
        groups = [filled-set(c) for c in (blue,red)]
        assert all(len(g)==pick(hull(g)) for g in groups)
    for p in src:
        for oriented in (True,False):
            assert scan(groups[0],p,oriented)==scan(groups[1],p,oriented)
    return pick(poly)-len(red)


def invariant(w):
    """Sum of anharmonic invariants of all unordered pencil quadruples."""
    prime = 1000003
    points = [tuple(x%prime for x in p) for p in w['sources']]
    assert all(det(*tri)%prime for tri in combinations(points,3))
    acc = 0
    for p in points:
        for a,b,c,d in combinations([q for q in points if q!=p],4):
            r = det(p,a,c)*det(p,b,d)*pow(det(p,a,d)*det(p,b,c),-1,prime)%prime
            acc += (r*r-r+1)**3 * pow((r*(1-r))**2,-1,prime)
    return acc%prime


def pyramid():
    w = json.loads((R.parent/'seven-point-xrays/three.json').read_text())
    # Integer translation/shear, unit-height apex. Slices at the only
    # integral heights are the convex hull of the base and a singleton.
    def tr(p):
        x,y = p
        return (x+y+4,y-7)
    a,b,s = [list(map(tr,w[k])) for k in ('red','blue','sources')]
    h = hull(a+b)
    for p,q in combinations(s,2):
        signs={det(p,q,v)>0 for v in h}
        assert len(signs)==1 and all(det(p,q,v) for v in h)
    layer = {q for q in product(*(range(min(z),max(z)+1) for z in zip(*h)))
             if all(det(x,y,q)>=0 for x,y in edges(h))}
    groups=[]
    for omit in (a,b):
        base = layer-set(omit)
        assert len(base)==pick(hull(base)) and len(hull(base))>=3
        groups.append({(*p,0) for p in base}|{(7,-4,1)})
    assert len(groups[0]^groups[1])==6 and all(len(g)==88 for g in groups)
    for p in s:
        for orient in (True,False):
            assert scan(groups[0],(*p,0),orient)==scan(groups[1],(*p,0),orient)


if __name__=='__main__':
    for path in sorted(R.glob('witness-*.json')):
        print(path.name,check(json.loads(path.read_text()),True))
    invariants=[]
    for k in (0,1):
        w=generate(k)
        check(w)
        invariants.append(invariant(w))
    print('invariants',invariants)
    assert invariants[0]!=invariants[1]
    # H under 60/(t+2), in primitive coordinates on an oblique line.
    ts=[0,-60,60,30,20,12]
    s=[(10+3*t,12-2*t) for t in ts]
    w=decide(s)['witness']
    assert w['sources']==s
    check(w)
    pyramid()
    for s in ([(0,0),(1,0),(0,1),(1,1)],[(7,8),(2,-1),(3,6),(-5,3)],
              [(1,4),(4,10),(-1,0),(2,11)],[(10**100,1),(1,5),(7,9)]):
        r=decide(s)
        w=r.get('witness') or r['dilated_witness']
        assert list(map(tuple,w['sources']))==[(x*r.get('dilation',1),y*r.get('dilation',1)) for x,y in s]
        check(w)
    w=json.loads((R/'witness-square84.json').read_text())
    w['sources'][0]=[-84,-117]
    try: check(w)
    except AssertionError: pass
    else: raise AssertionError('bad source accepted')
    print('six prescribed, spatial, transport, huge-coordinate and corrupt controls passed')
