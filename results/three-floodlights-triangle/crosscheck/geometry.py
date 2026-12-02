"""Independent coverage checks. Standard library, one process, under 100 MB.

Clip the reference triangle against all three dark half-planes. Trig is
numerical (Decimal), clipping and orientation tests use rational arithmetic.
The separate finite-point free-aim control uses binary64 angular intervals.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from itertools import permutations, product
from math import atan2, cos, pi, radians, sin, sqrt
from random import Random

getcontext().prec = 95
PI = D("3.141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342")
REFERENCE = [(F(0), F(0)), (F(1), F(0)), (F(0), F(1))]


def rotation(degrees):
    # The construction always uses scaled widths <= 120 degrees.
    t = D(degrees) * PI / 180
    c, s = D(1), t
    dc, ds = c, s
    for k in range(1, 80):
        dc *= -t*t / (2*k*(2*k-1))
        ds *= -t*t / (2*k*(2*k+1))
        c += dc
        s += ds
    return F(c), F(s)


def det(u, v):
    return u[0]*v[1] - u[1]*v[0]


def sub(p, q):
    return p[0]-q[0], p[1]-q[1]


def clip(poly, values):
    def height(p):
        x, y = p
        return values[0]*(1-x-y) + values[1]*x + values[2]*y
    out = []
    for i, p in enumerate(poly):
        q = poly[i-1]
        hp, hq = height(p), height(q)
        if (hp < 0 < hq) or (hq < 0 < hp):
            out.append(tuple((hp*b-hq*a)/(hp-hq) for a, b in zip(p, q)))
        if hp >= 0:
            out.append(p)
    return out


def dark_area(v, widths):
    # Values of the inward rotated-ray determinant at the three vertices
    # determine it on the entire affine triangle.
    orient = 1 if det(sub(v[1], v[0]), sub(v[2], v[0])) > 0 else -1
    poly = REFERENCE
    for i, (c, s) in enumerate(widths):
        x, y = sub(v[(i+1) % 3], v[i])
        ray = (c*x-orient*s*y, c*y+orient*s*x)
        values = [orient*det(ray, sub(p, v[i])) for p in v]
        poly = clip(poly, values)
    return abs(sum(det(p, poly[i-1]) for i, p in enumerate(poly)))/2


def cyclic(v, degrees):
    widths = list(map(rotation, degrees))
    return [dark_area(v, widths[i:]+widths[:i]) for i in range(3)]


def finite_free_aim(total):
    # Distinct points near each vertex have almost the same view from a
    # distant lamp, but require quite different directions from that vertex.
    v = [0j, 1+0j, complex(.5, sqrt(3)/2)]
    points = [sum(v)/3]
    for i, z in enumerate(v):
        edge = v[(i+1)%3]-z
        for radius, deg in product((1e-6, 3e-6, .0001, .01, .3, .5), (0.0, 0.00001, 15, 30, 45, 59.99999, 60.0)):
            points.append(z+radius*edge*complex(cos(radians(deg)), sin(radians(deg))))
    def masks(z, width):
        angles = [atan2((p-z).imag, (p-z).real) for p in points]
        # Any nonempty feasible interval can move its left endpoint to the
        # first direction it contains without losing any covered directions.
        return {sum(1 << j for j, b in enumerate(angles)
                    if (b-a) % (2*pi) <= radians(width)+1e-13) for a in angles}
    for widths in set(permutations((1e-10, (total-1e-10)/2, (total-1e-10)/2))):
        options = [masks(z, w) for z, w in zip(v, widths)]
        if any(a | b | c == (1 << len(points))-1 for a,b,c in product(*options)):
            return True
    return False


def main():
    rng = Random(19981129)
    histogram = [0]*4
    def test(v, split):
        count = cyclic(v, split).count(0)
        if count == 0:
            raise AssertionError((v, split))
        histogram[count] += 1
    for i in range(1800):
        # Include obtuse and nearly equilateral shapes, both orderings.
        v = [(0,0), (1000,0), (rng.randint(-800,1800), rng.randint(1,1700))]
        if i % 3 == 0:
            v[2] = (500+rng.randint(-65,65), 866+rng.randint(-65,65))
        if i % 2:
            v.reverse()
        p,q = sorted(rng.sample(range(1,12000),2))
        test(v, [D(z)/100 for z in (p,q-p,12000-q)])
    for k in (3, 9, 18, 36, 60):
        e = D(10)**-k
        for v in ([(0,0),(1,0),(F(1,3),F(e))],
                  [(0,0),(1,0),(F(1,2),F(D(3).sqrt()/2))]):
            for ordered in (v, v[::-1]):
                for split in ([e,e,120-2*e],[e,60-e/2,60-e/2],[40,40+e,40-e]):
                    test(ordered,split)
    assert all(cyclic([(0,0),(2,0),(1,F(D(3).sqrt()))], [10,10,10]))
    print("Successful cyclic rows 0/1/2/3, case counts:", histogram)
    for total in (90, 115, 119.9, 120.001):
        covered = finite_free_aim(total)
        assert covered == (total > 120)
        print(f"127-sample arbitrary-aim test, total {total}: {covered}")

if __name__ == "__main__":
    main()
