"""Numerical candidate search, using the independent strip solver. Does not certify geometry."""

import math
from random import Random
import subprocess
import sys
import numpy as np


def trial(binary, n, q, low, sites, offsets):
    # Collapsed anchors. Retain intersections of the two direction combs.
    p = np.array([sites[0], (0, -1), sites[1], (0, 1), sites[2]], dtype=float)
    direction = np.roll(p, -1, axis=0) - p

    def cross(a, b):
        return a[..., 0] * b[..., 1] - a[..., 1] * b[..., 0]

    if any(np.min(cross(e, p - v)) < -1e-10 for e, v in zip(direction, p)):
        return None
    angles = [
        (np.arange(-n * q, n * q) + f) * math.pi * 1.0003 / (n * q) for f in offsets
    ]
    u, v = angles[0][:, None], angles[1][None, :]
    d = np.sin(u + v)
    with np.errstate(divide="ignore", invalid="ignore"):
        x = 2 * np.sin(u) * np.sin(v) / d
        y = np.sin(v - u) / d
        keep = (x * np.sin(u) > 0) & (x * np.sin(v) > 0)
        for (a, b), (c, e) in zip(p, direction):
            keep &= c * (y - b) - e * (x - a) > 1e-12
    i, j = np.nonzero(keep)
    i = i - n * q
    j = j - n * q
    # Both combs have their first positive angle at label 0.
    cut = -min(i.min(), j.min())
    labels = cut + max(i.max(), j.max()) + 1
    if labels >= 128:
        return None
    coords = np.column_stack((x[keep], y[keep]))
    data = [f"{labels} {cut} {q} {low} {n - 3 - low}", str(len(i))]
    data.extend(f"{r + cut} {c + cut}" for r, c in zip(i, j))
    for k in (0, 2, 4):
        delta = coords - p[k]
        a = np.arctan2(cross(direction[k], delta), delta @ direction[k])
        order = a.argsort()
        a = a[order]
        stop = a.searchsorted(a + math.pi / n + 1e-12, side="right")
        opts = np.flatnonzero(np.r_[True, stop[1:] > stop[:-1]])
        data.extend((" ".join(map(str, order)), str(len(opts))))
        data.extend(f"{l} {stop[l]}" for l in opts)
    out = subprocess.check_output([binary], input="\n".join(data) + "\n", text=True)
    return out.split()[0]


def proposals():
    rng = Random(53291)
    for k in range(20):
        for n in range(26, 5, -1):
            q = min(6 if k % 2 else 5, max(2, 114 // n))
            # Include an exploration of much less balanced cluster budgets.
            shift = rng.choice([0, 0, 0, 1, 2, 3]) if n >= 13 else 0
            low = (n - 3) // 2 - shift
            r = rng.uniform(1.55, 2.5)
            l = rng.uniform(2.6, 3.8)
            h = rng.uniform(1.65, 2.25)
            skew = rng.uniform(-0.35, 0.35)
            sites = [
                (-l * rng.uniform(0.90, 1.1), -h + skew),
                (r, rng.uniform(-0.2, 0.2)),
                (-l * rng.uniform(0.90, 1.1), h + skew),
            ]
            yield n, q, low, sites, (rng.random(), rng.random())


if __name__ == "__main__":
    for k, case in enumerate(proposals()):
        ans = trial(sys.argv[1], *case)
        print(k, *case, ans, flush=True)
