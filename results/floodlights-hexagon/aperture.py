"""Exact all-aiming obstruction for six lights below 30 degrees."""

from functools import cmp_to_key
from pathlib import Path
import json
from verify import turns, det, dot, sub


def aiming(vertices, points, num, den):
    full = (1 << len(points)) - 1

    def tree(ls):
        if len(ls) == 1:
            m, i = ls[0]
            return (m, 1, i, None)
        k = len(ls) // 2
        a, b = tree(ls[:k]), tree(ls[k:])
        return (a[0] | b[0], len(ls), None, (a, b))

    trees = []
    for v in vertices:
        ds = [sub(p, v) for p in points]
        seq = sorted(range(len(ds)), key=cmp_to_key(lambda i, j: -det(ds[i], ds[j])))
        end = 0
        active = 0
        opts = []
        for h in seq:
            while end < len(seq):
                u = ds[seq[end]]
                if dot(ds[h], u) <= 0 or den * det(ds[h], u) > num * dot(ds[h], u):
                    break
                active |= 1 << seq[end]
                end += 1
            if not opts or active & ~opts[-1][0]:
                opts.append((active, h))
            active &= ~(1 << h)
        trees.append(tree(opts))
    calls = 0

    def visit(nodes):
        nonlocal calls
        calls += 1
        union = 0
        for m, _, _, _ in nodes:
            union |= m
        if union != full:
            return None
        i = max(range(len(nodes)), key=lambda j: nodes[j][1])
        if nodes[i][1] == 1:
            return [z[2] for z in nodes]
        for c in nodes[i][3]:
            hit = visit(nodes[:i] + [c] + nodes[i + 1 :])
            if hit is not None:
                return hit
        return None

    return visit(trees), calls


def replay():
    d = json.loads(Path(__file__).with_name("aperture.json").read_text())
    p = d["vertices"]
    pts = d["points"]
    t = d["tangent"]
    turns(p)
    for i, v in enumerate(p):
        edge = sub(p[(i + 1) % 6], v)
        assert all(det(edge, sub(x, v)) > 0 for x in pts)
    assert aiming(p, pts[:1], *t)[0] is not None
    if "upper" in d:
        from boxes import covers

        assert len(d["starts"]) == len(p) == 6 and covers(p, 0, d["starts"], d["upper"])
    ans, nodes = aiming(p, pts, *t)
    assert ans is None
    print(
        "six-light obstruction at tangent",
        t,
        "points",
        len(pts),
        "nodes",
        nodes,
        flush=True,
    )


if __name__ == "__main__":
    replay()
