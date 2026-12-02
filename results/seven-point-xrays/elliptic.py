"""Exact chord construction on y² + a1*x*y + a3*y = x³ + a2*x² + a4*x + a6."""
from fractions import Fraction as Q
from math import lcm
import json
from pathlib import Path


def negative(curve, p):
    if p is None:
        return None
    x, y = p
    a1, _, a3, _, _ = curve
    return x, -y - a1*x - a3


def add(curve, p, q):
    if p is None:
        return q
    if q is None:
        return p
    if negative(curve, p) == q:
        return None
    a1, a2, a3, a4, _ = curve
    x, y = p
    u, v = q
    if p == q:
        slope = Q(3*x*x + 2*a2*x + a4 - a1*y, 2*y + a1*x + a3)
    else:
        slope = Q(v-y, u-x)
    z = slope*slope + a1*slope - a2 - x - u
    return negative(curve, (z, y+slope*(z-x)))


def make(curve, torsion, order, a, b=None):
    h = [None]
    for _ in range(1, order):
        h.append(add(curve, h[-1], torsion))
    assert len(set(h)) == order and add(curve, h[-1], torsion) is None
    if b is None:
        b = add(curve, add(curve, a, a), a)
    c = negative(curve, add(curve, a, b))
    groups = [[add(curve, q, t) for t in h] for q in (a, b, c)]
    # Independent positive axis scales are affine and preserve incidences.
    scales = [lcm(*(Q(p[i]).denominator for g in groups for p in g)) for i in (0, 1)]
    return {k:[[int(x*scales[0]), int(y*scales[1])] for x,y in g]
            for k,g in zip(('red','blue','sources'),groups)}


if __name__ == '__main__':
    witness = make((-55,-448,-448,0,0), (0,0), 7, (-224,-4704))
    Path(__file__).with_name('seven.json').write_text(json.dumps(witness,indent=1)+'\n')
    curve = (Q(359,320), Q(663,6400), Q(663,6400), 0, 0)
    witness = make(curve, (0,0), 12, (Q(-663,4900),Q(33813,1372000)))
    Path(__file__).with_name('twelve.json').write_text(json.dumps(witness,indent=1)+'\n')

def sharp_examples():
    """Equal-size pencils and color classes, including octagon and dodecagon controls."""
    curve=(Q(359,320),Q(663,6400),Q(663,6400),0,0)
    a=(Q(-663,4900),Q(33813,1372000))
    h=[None]
    for _ in range(11): h.append(add(curve,h[-1],(0,0)))
    for n in (2,3,4,6): yield n,make(curve,h[12//n],n,a)
    data=[(5,(-14,-15,-15,0,0),(-30,-180)),
          (8,(Q(-79,11),Q(-90,121),Q(-90,121),0,0),(Q(-1260,121),Q(-32400,1331))),
          (9,(-293,-12642,-12642,0,0),(-4998,-432180)),
          (10,(Q(163,205),Q(42,8405),Q(42,8405),0,0),(Q(-126,1681),Q(15876,344605)))]
    for n,curve,a in data: yield n,make(curve,(0,0),n,a)

def triple_on_line():
    """A projective chart making the identity finite, for an exactly-three-collinear class."""
    curve=(-55,-448,-448,0,0)
    a=(-224,-4704)
    h=[None]
    for _ in range(6): h.append(add(curve,h[-1],(0,0)))
    groups=[[add(curve,p,t) for t in h] for p in (a,negative(curve,a),None)]
    # W'=M W + Y is positive on the whole affine polygon, and nonzero at O.
    M=1+max(abs(p[1]) for g in groups for p in g if p is not None)
    def chart(p):
        if p is None: return Q(0),Q(1)
        x,y=p
        return Q(x,M+y),Q(y,M+y)
    groups=[[chart(p) for p in g] for g in groups]
    scale=lcm(*(v.denominator for g in groups for p in g for v in p))
    return {k:[(int(x*scale),int(y*scale)) for x,y in g]
            for k,g in zip(('red','blue','sources'),groups)}
