"""Continuous-product-cell certificate. The proof in PROOF.md explains the budget."""

from fractions import Fraction as F
from functools import cmp_to_key
from itertools import product
from math import sin, cos, radians, ceil
from verify import det, dot, sub, tan_bound
from graph import exclude


def mesh(h, w, offset, q):
    assert h >= w > 0 and h < 20 and q >= 1

    def ray(t):
        return round(10**10 * sin(radians(t))), round(10**10 * cos(radians(t)))

    widths = []
    bins = [[] for _ in range(q)]
    previous = {}
    for j in range(-ceil(160 / h), ceil(160 / h)):
        for k in range(q):
            t = (j + offset + (k + 0.5) / q - 0.5) * h
            a, b = ray(t - w / (2 * q)), ray(t + w / (2 * q))
            if (
                max(abs(t - w / (2 * q)), abs(t + w / (2 * q))) >= 160
                or a[0] * b[0] <= 0
            ):
                continue
            sign = a[0] > 0
            # Each open horizontal half-plane is an interval shorter than pi.
            if sign in previous:
                assert det(a, previous[sign]) >= 0
            previous[sign] = b
            assert dot(a, b) > 0
            d = F(det(b, a), dot(a, b))
            assert 0 < d < 1
            bins[k].append((a, b))
            widths.append(d - d**3 / 3)
    return bins, q * min(widths)


def cells(R, L, Y, bins_a, bins_b):
    boundary = [(-L, -Y), (0, -1), (R, 0), (0, 1), (-L, Y)]
    points = []
    for i, (a, b) in enumerate(bins_a):
        for j, (c, d) in enumerate(bins_b):
            verts = []
            for (s, C), (S, D) in product((a, b), (c, d)):
                z = C * S + s * D
                if s * S <= 0 or s * z <= 0:
                    break
                x, y = 2 * s * S, C * S - s * D
                if z < 0:
                    x, y, z = -x, -y, -z
                if any(
                    det(sub(v, u), (x - u[0] * z, y - u[1] * z)) <= 0
                    for u, v in zip(boundary, boundary[1:] + boundary[:1])
                ):
                    break
                # Every point of the cell is a distance >= .0001 from A,B:
                # angular sine at the opposite anchor >= .00005 throughout.
                assert (
                    4 * 10**8 * s * s > s * s + C * C
                    and 4 * 10**8 * S * S > S * S + D * D
                )
                verts.append((x, y, z))
            if len(verts) == 4:
                points.append((i, j, verts))
    return points


def windows(apex, points, bits, t):
    ranges = []
    for (_, _, verts), bit in zip(points, bits):
        ds = []
        for x, y, z in verts:
            u = x - apex[0] * z
            if apex[0] > 0:
                u = -u
            assert u > 0
            ds.append((u, y - apex[1] * z))
        ds.sort(key=cmp_to_key(lambda u, v: -det(u, v)))
        ranges.append((ds[0], ds[-1], bit))
    ends = sorted(ranges, key=cmp_to_key(lambda a, b: -det(a[1], b[1])))
    starts = sorted(ranges, key=cmp_to_key(lambda a, b: -det(a[0], b[0])))
    active = 0
    k = 0
    masks = []
    for _, e, bit in ends:
        while k < len(starts):
            s = starts[k][0]
            if det(e, s) > 0 and (
                dot(e, s) <= 0 or det(e, s) * t.denominator > dot(e, s) * t.numerator
            ):
                break
            active |= starts[k][2]
            k += 1
        if not masks or active & ~masks[-1]:
            masks.append(active)
        active &= ~bit
    return masks


def certify(N, R, L, Y, h, w, offset, q=1):
    bins, width = mesh(h, w, offset, q)
    # The same M=10^12*n^3 construction works for all n >= N.
    bend = (F(L, R) - (Y - 1)) / 2
    assert bend > 0
    # 2*asin(displacement / .0001) is the total enlargement per lamp.
    shift = (L + Y + bend) / (10**12 * N**2)
    assert shift * 10000 < F(1, 2)
    budget = F(355, 226) + 2 * (L + Y + bend) * 10000 / (10**12 * N)
    cap = int(budget / width)
    for u in range(q):
        for v in range(u, q):
            points = cells(R, L, Y, bins[u], bins[v])
            rows = sorted(set(i for i, j, verts in points))
            cols = sorted(set(j for i, j, verts in points))
            bits = [
                1 << (rows.index(i) * len(cols) + cols.index(j))
                for i, j, verts in points
            ]
            opts = [
                windows(p, points, bits, tan_bound(N))
                for p in ((R, 0), (-L, -Y), (-L, Y))
            ]
            success = exclude(opts, sum(bits), len(rows), len(cols), cap, cap)
            if not success:
                print("relaxation survives", N, h, q, u, v, flush=True)
                return False
    print("uniform exclusion", N, R, L, Y, h, w, offset, q, "cap", cap, flush=True)
    return True


if __name__ == "__main__":
    import sys

    N, R, L, Y = map(int, sys.argv[1:5])
    h, w, offset = map(float, sys.argv[5:8])
    excluded = certify(N, R, L, Y, h, w, offset, int(sys.argv[8]) if len(sys.argv) > 8 else 1)
    raise SystemExit(0 if excluded else 1)
