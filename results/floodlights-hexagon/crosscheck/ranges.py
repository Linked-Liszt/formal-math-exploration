"""Independent finite-interval checker. Pass a compiled 256-label strips solver."""

from fractions import Fraction as Q
from math import sin, cos, pi, lcm
import subprocess
import sys
from literal import HERE, cross, minus, rotated_windows


def verify(line, binary, stretch=1.002, require_exclusion=True):
    first, last, r, l, h, f, q, g, shift = line.split()
    n, m, q = map(int, (first, last, q))
    R, L, Y = map(Q, (r, l, h))
    tilt = Q(shift)
    assert abs(tilt) < 1 and 6 <= n <= m
    core = [(-L, -Y + tilt), (0, -1), (R, tilt), (0, 1), (-L, Y + tilt)]
    normals = [minus(v, u) for u, v in zip(core, core[1:] + core[:1])]
    bends = [
        (L * (1 - side * tilt) / R - (Y + side * tilt - 1)) / 2 for side in (-1, 1)
    ]
    assert min(bends) > 0 and Y - abs(tilt) >= 1
    displacement = (L + Y + abs(tilt) + max(bends)) / (10**12 * n * n)
    assert 4 * 10**6 * displacement < Q(1, 10**6)
    # Check every finite size at its actual sites, including the parity change.
    for size in range(n, m + 1):
        k = (size - 3) // 2

        def arc(j, side):
            t = Q(j, 10**12 * size**3)
            d = bends[int(side > 0)]
            return -L * t, side * (1 + (Y + side * tilt - 1) * t + d * t * (1 - t))

        p = [
            core[0],
            *(arc(j, -1) for j in reversed(range(k))),
            core[2],
            *(arc(j, 1) for j in range(size - 3 - k)),
            core[-1],
        ]
        scale = lcm(*(Q(z).denominator for v in p for z in v))
        hull = [(int(scale * x), int(scale * y)) for x, y in p]
        assert len(set(hull)) == size
        for v, w in zip(hull, hull[1:] + hull[:1]):
            edge = minus(w, v)
            assert all(cross(edge, minus(u, v)) > 0 for u in hull if u not in (v, w))

    def comb(offset):
        rays = {}
        for i in range(-n * q, n * q):
            t = (i + float(offset)) * stretch * pi / (n * q)
            if abs(t) < pi:
                rays[i] = round(10**10 * sin(t)), round(10**10 * cos(t))
        return rays

    rows, columns = comb(f), comb(g)
    targets = []
    indices = []
    # Use homogeneous supporting lines evaluated in integer arithmetic.
    lines = []
    for (a, b), (x, y) in zip(normals, core):
        values = list(map(Q, (-b, a, b * x - a * y)))
        den = lcm(*(z.denominator for z in values))
        lines.append(tuple(int(z * den) for z in values))
    for i, (u, v) in rows.items():
        for j, (w, h) in columns.items():
            if u * w <= 0:
                continue
            z = v * w + u * h
            if u * z <= 0:
                continue
            x, y = 2 * u * w, v * w - u * h
            if z < 0:
                x, y, z = -x, -y, -z
            if all(a * x + b * y + c * z > 0 for a, b, c in lines):
                assert all(10**12 * (x * x + (y + s * z) ** 2) > z * z for s in (-1, 1))
                targets.append((x, y, z))
                indices.append((i, j))
    lo = min(min(i, j) for i, j in indices)
    hi = max(max(i, j) for i, j in indices)
    assert all((i < 0) == (j < 0) for i, j in indices)
    data = [f"{hi - lo + 1} {-lo} {q} {(m - 3) // 2} {(m - 2) // 2}", str(len(indices))]
    data.extend(f"{i - lo} {j - lo}" for i, j in indices)
    for k, (x, y) in enumerate(core):
        ds = [(a - x * z, b - y * z) for a, b, z in targets]
        edge = normals[k]
        cluster = k in (1, 3)
        t = Q(355, 113 * n) + (Q(1, 10**6) if cluster else 0)
        # Round the strict rational upper bound upwards to eleven decimal places.
        z = (t - t**3 / 6 + t**5 / 120) / (1 - t * t / 2)
        tau = Q(-(-z.numerator * 10**11 // z.denominator), 10**11)
        seq, opts = rotated_windows(ds, edge, tau)
        if cluster:
            ordered = [indices[i][int(k == 3)] for i in seq]
            assert ordered == sorted(ordered) or ordered == sorted(
                ordered, reverse=True
            )
            assert all(abs(ordered[l] - ordered[r - 1]) < q for l, r in opts)
        else:
            data.extend((" ".join(map(str, seq)), str(len(opts))))
            data.extend(f"{l} {r}" for l, r in opts)
    if not require_exclusion:
        print("grid ready", n, q, len(targets), flush=True)
    ans = subprocess.check_output([binary], input="\n".join(data) + "\n", text=True)
    print(n, m, len(indices), ans.strip(), flush=True)
    if require_exclusion:
        assert ans.split()[0] == "excluded"
    return ans.split()[0]


if __name__ == "__main__":
    rows = (HERE / "ranges.txt").read_text().splitlines()
    assert [
        i for r in rows for i in range(int(r.split()[0]), int(r.split()[1]) + 1)
    ] == list(range(27, 110))
    if len(sys.argv) == 4 and sys.argv[2] == "deep":
        trials = [
            "25 25 2 3 2 0.5 12 0.5 0",
            "26 26 2 3 2 0.5 12 0.5 0",
            "25 25 1.82 3.32 2.06 0.25 12 0.75 -0.08",
            "24 24 1.9 3.2 2.05 0.4 13 0.6 -0.025",
            "23 23 2 3 2 0.5 13 0.5 0",
        ]
        verify(trials[int(sys.argv[3])], sys.argv[1], 1.0002, False)
        sys.exit(0)
    if sys.argv[2:] == ["asymmetric"]:
        verify("26 26 1.95 3.2 2.025 0.37 10 0.63 0.04", sys.argv[1], 1.0002, False)
        sys.exit(0)
    for row in rows:
        if len(sys.argv) == 2 or int(row.split()[0]) in map(int, sys.argv[2:]):
            verify(row, sys.argv[1])
