"""Finite angular grid obstruction. Standard library, single process.
Run without -O. Grid trigonometry proposes integer directions only.
"""

import argparse
from graph import exclude
from fractions import Fraction
from functools import cmp_to_key
from math import lcm, sin, cos, pi


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1]


def sub(p, q):
    return p[0] - q[0], p[1] - q[1]


def turns(p):
    for i, a in enumerate(p):
        b = p[(i + 1) % len(p)]
        assert all(det(sub(b, a), sub(c, a)) > 0 for c in p if c not in (a, b))


def polygon(n, R, L, Y, vertical=0):
    # Sample the parabola through (0,1), (-L,Y) on its strictly concave side.
    # epsilon chosen small enough to keep the turn toward R strict.
    k = (n - 3) // 2
    m = 10**12 * n**3

    def pt(j, sign):
        height = Y + sign * vertical
        bend = (L * (1 - sign * vertical) / R - (height - 1)) / 2
        assert bend > 0 and height >= 1
        t = Fraction(j, m)
        return -L * t, sign * (1 + (height - 1) * t + bend * t * (1 - t))

    a = [pt(j, -1) for j in reversed(range(k))]
    b = [pt(j, 1) for j in range(n - 3 - k)]
    return [(-L, -Y + vertical), *a, (R, vertical), *b, (-L, Y + vertical)]


def targets(n, R, L, Y, phase, stretch, subdiv=1, phase_b=None, boundary=None):
    # Rows and columns use the same signed directions toward the two sides.
    def grid(offset):
        rays = []
        for i in range(-n * subdiv, n * subdiv):
            t = (i + offset) * pi / (n * subdiv) * stretch
            if abs(t) < pi:
                rays.append((round(10**10 * sin(t)), round(10**10 * cos(t))))
        return rays

    rows = grid(phase)
    cols = grid(phase if phase_b is None else phase_b)
    boundary = boundary or [(-L, -Y), (0, -1), (R, 0), (0, 1), (-L, Y)]
    inequalities = []
    for a, b in zip(boundary, boundary[1:] + boundary[:1]):
        u, v = sub(b, a)
        normal = (-v, u, v * a[0] - u * a[1])
        m = lcm(*(Fraction(c).denominator for c in normal))
        inequalities.append(tuple(int(c * m) for c in normal))
    sites = []
    labels = []
    for i, (s, c) in enumerate(rows):
        for j, (S, C) in enumerate(cols):
            if s * S <= 0:
                continue
            z = c * S + s * C
            if z * s <= 0:
                continue
            x, y = 2 * s * S, c * S - s * C
            if z < 0:
                x, y, z = -x, -y, -z
            if all(A * x + B * y + C * z > 0 for A, B, C in inequalities):
                sites.append((x, y, z))
                labels.append((i, j))
    return sites, labels


def directions(observer, sites):
    x, y = map(Fraction, observer)
    scale = x.denominator * y.denominator
    X, Y = int(x * scale), int(y * scale)
    return [(u * scale - X * z, v * scale - Y * z) for u, v, z in sites]


def order(ds):
    # Strictly interior targets seen from a vertex span < pi.
    return sorted(range(len(ds)), key=cmp_to_key(lambda i, j: -det(ds[i], ds[j])))


def tan_bound(n, extra=0):
    # Alternating Taylor bounds on sin and cos, and pi < 355/113.
    x = Fraction(355, 113 * n) + extra
    return (x - x**3 / 6 + x**5 / 120) / (1 - x * x / 2)


def verify_labels(ds, labels, t, subdiv=1):
    groups = {}
    for d, g in zip(ds, labels):
        if g not in groups:
            groups[g] = [d, d]
        lo, hi = groups[g]
        if det(d, lo) > 0:
            groups[g][0] = d
        if det(hi, d) > 0:
            groups[g][1] = d
    keys = sorted(groups, key=cmp_to_key(lambda i, j: -det(groups[i][0], groups[j][0])))
    assert keys == sorted(keys) or keys == sorted(keys, reverse=True)
    for i, g in enumerate(keys):
        for h in keys[i + 1 :]:
            if abs(h - g) < subdiv:
                continue
            u, v = groups[g][1], groups[h][0]
            assert det(u, v) > 0 and det(u, v) * t.denominator > dot(u, v) * t.numerator
            break


def sweep(sites, ij, poly, k, t, subdiv=1, budget=None, observers=None):
    # Pack row incidence into a big integer with fixed stride.
    def compact(seq):
        if subdiv > 1:
            origin = min(seq)
            return [v - origin for v in seq], max(seq) - origin + 1
        vals = {v: i for i, v in enumerate(sorted(set(seq)))}
        return [vals[v] for v in seq], len(vals)

    I, nr = compact([i for i, j in ij])
    J, nc = compact([j for i, j in ij])
    bits = [1 << (i * nc + j) for i, j in zip(I, J)]
    full = sum(bits)

    def windows(apex):
        ds = directions(apex, sites)
        seq = order(ds)
        # Build all maximal windows, starting at first of each tied direction.
        masks = []
        end = 0
        mask = 0
        for start, h in enumerate(seq):
            while end < len(seq):
                d = ds[seq[end]]
                if (
                    dot(ds[h], d) <= 0
                    or det(ds[h], d) * t.denominator > dot(ds[h], d) * t.numerator
                ):
                    break
                mask |= bits[seq[end]]
                end += 1
            if not masks or mask & ~masks[-1]:
                masks.append(mask)
            mask &= ~bits[h]
        return masks

    if observers is None:
        observers = [poly[i] for i in (0, k + 1, -1)]
    options = [windows(p) for p in observers]
    assert 1 <= len(options) <= 3
    options.extend([[0]] * (3 - len(options)))
    a, b = budget or (k, len(poly) - 3 - k)
    return exclude(options, full, nr, nc, a, b, subdiv)


def check(n, R, L, Y, phase, stretch, subdiv=1, phase_b=None, last=None, vertical=0):
    last = last or n
    assert 6 <= n <= last
    R, L, Y = map(Fraction, (R, L, Y))
    assert abs(vertical) < 1
    poly = polygon(n, R, L, Y, vertical)
    bd = [(-L, -Y + vertical), (0, -1), (R, vertical), (0, 1), (-L, Y + vertical)]
    sites, ij = targets(n, R, L, Y, phase, stretch, subdiv, phase_b, bd)
    assert sites
    k = (n - 3) // 2
    assert len(poly) == len(set(poly)) == n
    turns(poly)
    # All intermediate polygons share the five-point hull. Distance > 10^-6
    # from each anchor bounds the widening after translating a lamp.
    bend = max(
        (L * (1 - s * vertical) / R - (Y + s * vertical - 1)) / 2 for s in (-1, 1)
    )
    bound = (L + Y + abs(vertical) + bend) / (10**12 * n**2)
    assert 4 * 10**6 * bound < Fraction(1, 10**6)
    for axis, anchor in enumerate([(0, -1), (0, 1)]):
        for x, y, z in sites:
            assert 10**12 * (x * x + (y - anchor[1] * z) ** 2) > z * z
        verify_labels(
            directions(anchor, sites),
            [e[axis] for e in ij],
            tan_bound(n, Fraction(1, 10**6)),
            subdiv,
        )
    result = sweep(
        sites, ij, poly, k, tan_bound(n), subdiv, ((last - 3) // 2, (last - 2) // 2)
    )
    print(
        n,
        last,
        R,
        L,
        Y,
        phase,
        stretch,
        subdiv,
        len(sites),
        "excluded" if result else "relaxation survives",
        flush=True,
    )
    return result


if __name__ == "__main__":
    import sys

    if len(sys.argv) == 1:
        from witness import check_witness

        check_witness()
        raise SystemExit(0)
    p = argparse.ArgumentParser()
    p.add_argument("n", type=int, nargs="?", default=45)
    for name, d in [("R", "3"), ("L", "4"), ("Y", "2")]:
        p.add_argument("--" + name, type=Fraction, default=Fraction(d))
    p.add_argument("--phase", type=float, default=0.5)
    p.add_argument("--stretch", type=float, default=1.002)
    p.add_argument("--subdiv", type=int, default=1)
    p.add_argument("--phase-b", type=float)
    p.add_argument("--last", type=int)
    p.add_argument("--vertical", type=Fraction, default=0)
    a = p.parse_args()
    raise SystemExit(0 if check(**vars(a)) else 1)
