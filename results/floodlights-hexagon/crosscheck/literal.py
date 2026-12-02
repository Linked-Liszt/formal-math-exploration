"""Exact independent front end. Run with the compiled strips.cpp as argument."""

from bisect import bisect_right
from fractions import Fraction as Q
from math import gcd
from pathlib import Path
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parents[1]


def cross(p, q):
    return p[0] * q[1] - p[1] * q[0]


def minus(p, q):
    return p[0] - q[0], p[1] - q[1]


def rotated_windows(dirs, edge, tangent):
    # The coordinate -cot(angle relative to edge) increases throughout (0,pi).
    slopes = []
    for p in dirs:
        h = cross(edge, p)
        assert h > 0
        slopes.append(Q(-sum(a * b for a, b in zip(p, edge)), h))
    seq = sorted(range(len(dirs)), key=slopes.__getitem__)
    ordered = [slopes[i] for i in seq]
    intervals = []
    for j, i in enumerate(seq):
        if j and ordered[j - 1] == ordered[j]:
            continue
        x, y = dirs[i]
        a, b = tangent.numerator, tangent.denominator
        end = (b * x - a * y, a * x + b * y)
        h = cross(edge, end)
        stop = (
            len(seq)
            if h <= 0
            else bisect_right(ordered, Q(-sum(v * w for v, w in zip(edge, end)), h))
        )
        if not intervals or intervals[-1][1] < stop:
            intervals.append((j, stop))
    return seq, intervals


def run(binary, single=False):
    data = json.loads((HERE / "witness.json").read_text())
    assert data["block"] == 4 and data["targets"] == 4787
    d = data["scale"]
    verts = [tuple(v) for v in data["vertices"]]
    m = 10**12 * 27**3
    arc = [(-3 * Q(j, m), 1 + Q(j, m) + Q(j, m) * (1 - Q(j, m)) / 4) for j in range(12)]
    expected = [(-3, -2), *((x, -y) for x, y in reversed(arc)), (2, 0), *arc, (-3, 2)]
    assert d > 0 and len(set(verts)) == 27
    assert verts == [(d * x, d * y) for x, y in expected]
    for a, b in zip(verts, verts[1:] + verts[:1]):
        assert all(
            cross(minus(b, a), minus(c, a)) > 0 for c in verts if c not in (a, b)
        )
    # Intersect the two full lines at A and B by homogeneous cross product.
    sites = []
    ij = []
    for i, u, v in data["rows"]:
        for j, w, h in data["columns"]:
            X, Y, Z = 2 * u * w, v * w - u * h, v * w + u * h
            if not Z or X * Z * u <= 0 or X * Z * w <= 0:
                continue
            g = gcd(X, Y, Z) * (1 if Z > 0 else -1)
            X, Y, Z = X // g, Y // g, Z // g
            if (
                X > -3 * Z
                and 2 * Y < 2 * Z - X
                and -2 * Y < 2 * Z - X
                and 3 * Y < 3 * Z - X
                and -3 * Y < 3 * Z - X
            ):
                sites.append((X, Y, Z))
                ij.append((i, j))
    assert len(sites) == len(set(sites)) == len(set(ij)) == 4787
    if single:
        sites, ij = sites[:1], ij[:1]
    # Taylor upper bound for tan(t) at t=355/(113*27), and this is less than 1171/10000.
    t = Q(355, 113 * 27)
    tangent = Q(1171, 10000)
    assert (t - t**3 / 6 + t**5 / 120) / (1 - t * t / 2) < tangent
    options = []
    for k, p in enumerate(verts):
        rays = [(X * d - p[0] * Z, Y * d - p[1] * Z) for X, Y, Z in sites]
        seq, intervals = rotated_windows(rays, minus(verts[(k + 1) % 27], p), tangent)
        if k in (0, 13, 26):
            options.append((seq, intervals))
        else:
            labels = [ij[i][int(k > 13)] for i in seq]
            assert labels == sorted(labels) or labels == sorted(labels, reverse=True)
            assert all(abs(labels[l] - labels[r - 1]) < 4 for l, r in intervals)
    # Both axes have the same zero-angle cut before original label 108.
    assert all((i < 108) == (j < 108) for i, j in ij)
    payload = ["103 65 4 12 12", str(len(ij))]
    payload.extend(f"{i - 43} {j - 43}" for i, j in ij)
    for seq, intervals in options:
        payload.append(" ".join(map(str, seq)))
        payload.append(str(len(intervals)))
        payload.extend(f"{l} {r}" for l, r in intervals)
    print(
        "targets",
        len(sites),
        "start counts",
        [len(opt[1]) for opt in options],
        flush=True,
    )
    result = subprocess.check_output(
        [binary], input="\n".join(payload) + "\n", text=True
    )
    print(result.strip(), flush=True)
    assert result.split()[0] == ("feasible" if single else "excluded")


if __name__ == "__main__":
    # Tied starts and a hit exactly at the closed right endpoint.
    seq, windows = rotated_windows([(1, 1), (2, 2), (0, 1)], (1, 0), Q(1))
    assert windows == [(0, 3)]
    run(sys.argv[1], True)
    run(sys.argv[1])
