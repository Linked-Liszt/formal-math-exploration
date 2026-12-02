"""Replay the smallest stored polygon directly at its actual vertices."""

import json
from fractions import Fraction
from pathlib import Path
from verify import det, sub, turns, directions, verify_labels, tan_bound, sweep


def check_witness():
    data = json.loads(Path(__file__).with_name("witness.json").read_text())
    scale = data["scale"]
    p = [(Fraction(x, scale), Fraction(y, scale)) for x, y in data["vertices"]]
    n = len(p)
    k = (n - 3) // 2
    q = data["block"]
    assert scale > 0 and len(set(p)) == n
    turns(p)
    core = [p[i] for i in (0, k, k + 1, k + 2, -1)]
    assert core[1] == (0, -1) and core[3] == (0, 1)
    sites = []
    labels = []
    # The five-point subhull is contained in the actual polygon.
    for i, s, c in data["rows"]:
        for j, S, C in data["columns"]:
            z = c * S + s * C
            if s * S <= 0 or z * s <= 0:
                continue
            x, y = 2 * s * S, c * S - s * C
            if z < 0:
                x, y, z = -x, -y, -z
            if all(
                det(sub(b, a), (x - a[0] * z, y - a[1] * z)) > 0
                for a, b in zip(core, core[1:] + core[:1])
            ):
                sites.append((x, y, z))
                labels.append((i, j))
    assert len(sites) == data["targets"] and len(set(labels)) == len(sites)
    for i, observer in enumerate(p):
        if i in (0, k + 1, n - 1):
            continue
        axis = int(i > k)
        verify_labels(
            directions(observer, sites), [ij[axis] for ij in labels], tan_bound(n), q
        )
    assert sweep(sites, labels, p, k, tan_bound(n), q)
    print(
        "actual-vertex exclusion:",
        n,
        "vertices,",
        len(sites),
        "rational targets",
        flush=True,
    )


if __name__ == "__main__":
    check_witness()
