"""Cyclic octagon in the chart with centers [1:0:0], (0,0), [0:1:0], (1,1).
Chart parameters are rationals with nonzero construction denominators.
"""
from fractions import Fraction as Q
if __package__:
    from .baseline import _rational
else:
    from baseline import _rational


def octagon(u, v, w):
    u, v, w = (Q(_rational(a, "chart parameter")) for a in (u,v,w))
    z = u*w*(v-1)/(u*v-u*w+v*w-v)
    def meet(x, y, X, Y):
        t = (Y-X)/(x*(Y-1)-y*(X-1))
        return x*t, y*t
    a,b = meet(u,v,w,z), meet(w,z,u,v)
    return ([(u,v),(a[0],b[1]),(w,z),(b[0],a[1])],
            [(w,v),a,(u,z),b])


def square(u,v,w):
    def image(p):
        x,y = p
        return y/(1+y-x), 1/(1+y-x)
    return [[image(p) for p in group] for group in octagon(u,v,w)]
