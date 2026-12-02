"""Independent midpoint ray projector, plus exact six-site line bins (standard library)."""
from collections import defaultdict
from itertools import product
from math import asinh, exp, fsum, hypot, sqrt
from sys import argv


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def unit(v):
    return tuple(x / sqrt(dot(v, v)) for x in v)


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def pair(a, b):
    return [tuple(x + sign*y for x, y in zip(a, b)) for sign in (1, -1)]


def project(field, origin, direction, polarization, interval, count):
    u, e = unit(direction), unit(polarization)
    assert abs(dot(u, e)) < 1e-12
    bins = [[], [], [], []]
    start, stop = interval
    step = (stop-start)/count
    for i in range(count):
        t = start + (i + 0.5)*step
        x = tuple(o+t*v for o, v in zip(origin, u))
        for side, m in enumerate(field(*x)):
            assert abs(dot(m, m)-1) < 1e-12
            bins[2*side].append(dot(m, u))
            bins[2*side+1].append(dot(m, e)**2)
    return tuple(step*fsum(values) for values in bins)


def radial(x, y, z):
    if not 1 < hypot(x, y, z) < 2:
        return ()
    return pair((0, 0, 0), unit((x, y, z)))


def half_flip(x, y, z):
    fields = radial(x, y, z)
    if fields and z < 0:
        return fields[:1]*2
    return fields


def cube(x, y, z):
    p = (x, y, z)
    j = max(range(3), key=lambda i: abs(p[i]))
    if abs(p[j]) >= 1:
        return ()
    s = 1 if p[j] >= 0 else -1
    L = (0, 1 if x >= 0 else -1, 0) if abs(x) >= abs(y) else (-1 if y >= 0 else 1, 0, 0)
    return pair(tuple(0.8*v for v in L), tuple(0.6*s*(i == j) for i in range(3)))


def ring(x, y, z):
    rho = hypot(x, y)
    s = hypot(rho-2, z)
    if s >= 0.5:
        return ()
    # f'/2 divided by s, continued to the tube centre
    p = -4*(1-4*s*s)**3
    c = sqrt(1-(p*s)**2)
    return pair((-c*y/rho, c*x/rho, 0), (p*(rho-2)*x/rho, p*(rho-2)*y/rho, p*z))


def smooth_step(x):
    if x <= 0:
        return 0
    if x >= 1:
        return 1
    a, b = exp(-1/x), exp(-1/(1-x))
    return a/(a+b)


def exact_ray_ring(x, y, z):
    rho = hypot(x, y)
    s = hypot(rho-4, z)
    if s >= 2:
        return ()
    v = s*s-1
    density = 2*(smooth_step(4*(v-.125))-smooth_step(4*(v-.625)))
    g = s*sqrt(max(v, 0))*density/8
    p = g/sqrt(2*(1+sqrt(1-g*g)))
    tilt = p/s if s else 0
    c = sqrt(1-p*p)
    return pair((-c*y/rho, c*x/rho, 0), (tilt*(rho-4)*x/rho, tilt*(rho-4)*y/rho, tilt*z))


def circulating(x, y, z):
    if hypot(x, y, z) >= 1:
        return ()
    a, b = unit((-y, x, 0)), unit((x, y, z))
    return pair(tuple(0.8*v for v in a), tuple(0.6*v for v in b))


def lattice():
    sites = [v for v in product((-1, 0, 1), repeat=3) if dot(v, v) == 1]
    dirs = [v for v in product((-1, 0, 1), repeat=3)
            if 0 < dot(v, v) <= 2 and next(t for t in v if t) > 0]
    for u in dirs + [(1, 1, 1)]:
        bins = defaultdict(lambda: [0, 0])
        for x, y, z in sites:
            a = (-y, x, 0) if not z else (1, 0, 0)
            fields = pair(tuple(4*i for i in a), (-3*x, -3*y, -3*z))
            key = cross((x, y, z), u)
            for j, m in enumerate(fields):
                bins[key][j] += dot(m, u)
            if (x, y, z) == (1, 0, 0) and u == (0, 0, 1):
                # Only one occupied site on this column. Denominator 25*2.
                assert [dot(m, (1, 1, 0))**2 for m in fields] == [1, 49]
        assert all(v[0] == v[1] for v in bins.values()) == (u != (1, 1, 1))
    print("lattice: nine matching direction sets, body diagonal distinct, XMLD 1/50 vs 49/50")


def run():
    # A common, deliberately asymmetric integration window includes all support.
    shell = half_flip if '--wrong-shell' in argv else radial
    for n in (2048, 8192, 32768):
        def ray(field, p, u, e):
            return project(field, p, u, e, (-5.03, 5.09), n)
        shell_res = 0
        for u in [(1, 2, 1), (0, 1, 2), (1, -2, 0)]:
            for p in [(0.4, 0.2, 0.1), (1.2, -0.6, 0.3), (0.2, 1.25, 0)]:
                a, b, c, d = ray(shell, p, u, cross(u, (1, 1, 1)))
                shell_res = max(shell_res, abs(a), abs(c), abs(b-d))
        cube_ray = ray(cube, (.75, .25, 0), (0, 0, 1), (1, 1, 0))
        oblique = ray(cube, (.21, .31, -.13), (1, 2, 3), (2, -1, 0))
        torus_z = ray(ring, (2.25, 0, 0), (0, 0, 1), (1, 1, 0))
        torus_h = ray(ring, (0, 1.9, .13), (1, 0, 0), (0, 3, 4))
        ball = ray(circulating, (.5, 0, 0), (0, 0, 1), (1, 1, 0))
        tol = 10*(10.12/n)
        print(n, "shell max", shell_res, "cube", cube_ray, "vortex vertical delta",
              torus_z[1]-torus_z[3], "horizontal delta", torus_h[1]-torus_h[3],
              "circulating delta", ball[1]-ball[3])
        assert shell_res < tol, "purported shell includes a visible XMCD contribution"
        assert abs(oblique[0]-oblique[2]) < tol
        assert max(abs(cube_ray[1]-1.63), abs(cube_ray[3]-.19)) < tol
        assert abs(ball[1]-ball[3]-.96*asinh(sqrt(3))) < tol
        assert abs(torus_z[0]-torus_z[2]) < tol and torus_z[1]-torus_z[3] < -.1
        assert max(abs(torus_h[i]-torus_h[i+2]) for i in (0, 1)) < tol
    a, b, c, d = project(exact_ray_ring, (5, 0, 0), (0, 0, 1),
                         (1, 1, 0), (-2.13, 2.29), 8192)
    assert abs(a-c) < 1e-10 and abs(b-d-.125) < 1e-10
    print("smooth manufactured ray", b-d)
    lattice()


if __name__ == "__main__":
    run()
