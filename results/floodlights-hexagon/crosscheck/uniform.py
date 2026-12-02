"""Independent angular cells for every n >= 110. Audit all nine ordered phases."""

from fractions import Fraction as Q
from itertools import product
from math import sin, cos, radians
import subprocess
import sys
from literal import cross


def mesh():
    bins = [[] for _ in range(3)]

    def ray(d):
        t = radians(float(d))
        return (round(10**9 * sin(t)), round(10**9 * cos(t)))

    widths = []
    last = {}
    for j, k in product(range(-44, 45), range(3)):
        mid = (j + Q(513, 1000) + Q(k - 1, 3)) * Q(361, 100)
        gap = Q(3609, 6000)
        if abs(mid) + gap >= 160:
            continue
        p, r = ray(mid - gap), ray(mid + gap)
        if p[0] * r[0] <= 0:
            continue
        sign = p[0] > 0
        if sign in last:
            assert cross(p, last[sign]) >= 0
        last[sign] = r
        den = p[0] * r[0] + p[1] * r[1]
        assert den > 0
        t = Q(cross(r, p), den)
        assert 0 < t < 1
        widths.append(t - t**3 / 3)
        bins[k].append((p, r))
    w = min(widths)
    # L+Y+d=21/4. Two angular margins at each of at most n/2 lamps.
    cap = (Q(355, 226) + 2 * Q(21, 4) * 10000 / (10**12 * 110)) // (3 * w)
    assert cap == 24
    return bins, cap


def cell(row, col):
    vertices = []
    for (u, v), (a, b) in product(row, col):
        if u * a <= 0:
            return None
        z = v * a + u * b
        if z * u <= 0:
            return None
        x, y = 2 * u * a, v * a - u * b
        if z < 0:
            x, y, z = -x, -y, -z
        if not (x > -3 * z and 2 * abs(y) < 2 * z - x and 3 * abs(y) < 3 * z - x):
            return None
        for h, k in ((u, v), (a, b)):
            assert 4 * 10**8 * h * h > h * h + k * k
        vertices.append((x, y, z))
    return vertices


def solve(binary, ra, cb, budget, tau):
    pairs = []
    for i, row in enumerate(ra):
        for j, col in enumerate(cb):
            v = cell(row, col)
            if v:
                pairs.append((i, j, v))
    axes = []
    for axis, bins in enumerate((ra, cb)):
        used = sorted({p[axis] for p in pairs})
        axes.append(
            [[i for i in used if (bins[i][0][0] > 0) == side] for side in (False, True)]
        )
    cut = max(len(a[0]) for a in axes)
    labels = cut + max(len(a[1]) for a in axes)

    def idx(axis, i):
        left, right = axes[axis]
        return left.index(i) if i in left else cut + right.index(i)

    inp = [f"{labels} {cut} 1 {budget} {budget}", str(len(pairs))]
    inp.extend(f"{idx(0, i)} {idx(1, j)}" for i, j, _ in pairs)
    for X, Y in ((-3, -2), (2, 0), (-3, 2)):
        projections = []
        for _, _, v in pairs:
            slopes = []
            for x, y, z in v:
                dx = (x - X * z) * (-1 if X > 0 else 1)
                assert dx > 0
                slopes.append(Q(y - Y * z, dx))
            projections.append((min(slopes), max(slopes)))
        packed = []
        windows = []
        # At the smallest upper endpoint among cells hit, retain every
        # projection intersecting the forward closed interval of width atan(tau).
        for start in sorted({r for _, r in projections}):
            end = None if start * tau >= 1 else (start + tau) / (1 - start * tau)
            ids = [
                i
                for i, (l, r) in enumerate(projections)
                if start <= r and (end is None or l <= end)
            ]
            windows.append((len(packed), len(packed) + len(ids)))
            packed.extend(ids)
        inp.extend([str(len(packed)), " ".join(map(str, packed)), str(len(windows))])
        inp.extend(f"{l} {r}" for l, r in windows)
    ans = subprocess.check_output(
        [binary, "--lists"], text=True, input="\n".join(inp) + "\n"
    )
    print(len(pairs), ans.strip(), flush=True)
    assert ans.split()[0] == "excluded"


if __name__ == "__main__":
    bins, budget = mesh()
    t = Q(355, 113 * 110)
    tau = Q(286, 10000)
    assert t / (1 - t * t / 2) < tau
    for u, v in product(range(3), repeat=2):
        print("phases", u, v, end=" ", flush=True)
        solve(sys.argv[1], bins[u], bins[v], budget, tau)
