"""Independent exact dual-plane divisibility test, via binary restrictions."""
from flint import fmpq_poly
from fractions import Fraction as Q

def pencil_ratio(red,blue,p):
    def binary(pts):
        f=fmpq_poly([1])
        for x,y in pts:
            f*=fmpq_poly([x-p[0],y-p[1]])
        return f
    u,v=binary(red),binary(blue)
    if not u or not v or u.degree()!=v.degree(): return None
    ratio=u.leading_coefficient()/v.leading_coefficient()
    if u!=v*ratio: return None
    return ratio

def balanced(w):
    ratios=[pencil_ratio(w['red'],w['blue'],p) for p in w['sources']]
    return bool(ratios) and None not in ratios and len(set(map(str,ratios)))==1
