"""Independent finite-target feasibility test by unions of exact coverage masks."""

from pathlib import Path
from functools import cmp_to_key
from fractions import Fraction as F

P = [
    (781793, -322445),
    (467830, 262980),
    (-112190, 61386),
    (-53778, -418009),
    (235405, -648605),
]


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def solve(points, num):
    m = len(points)
    full = (1 << m) - 1
    covers = []
    for i, v in enumerate(P):
        rays = [sub(p, v) for p in points]
        # No angular sort: columns are ALL exact windows, starting at each ray.
        masks = [
            sum(
                1 << j
                for j, b in enumerate(rays)
                if 0 <= 10000 * det(a, b) <= num * dot(a, b)
            )
            for a in sorted(rays, key=cmp_to_key(lambda a, b: -det(a, b)))
        ]
        # A dominated option cannot create the only cover.
        largest = []
        for mask in sorted(set(masks), key=int.bit_count, reverse=True):
            if all(mask & ~other for other in largest):
                largest.append(mask)
        keep = set(largest)
        ordered = list(dict.fromkeys(m for m in masks if m in keep))

        def tree(masks):
            if len(masks) == 1:
                return masks[0], 1, None
            mid = len(masks) // 2
            left, right = tree(masks[:mid]), tree(masks[mid:])
            return left[0] | right[0], len(masks), (left, right)

        covers.append(tree(ordered))
    nodes = 0

    def visit(groups):
        nonlocal nodes
        nodes += 1
        mask = 0
        for union, _, _ in groups:
            mask |= union
        if mask != full:
            return False
        i = max(range(len(groups)), key=lambda j: groups[j][1])
        if groups[i][1] == 1:
            return True
        return any(visit(groups[:i] + [g] + groups[i + 1 :]) for g in groups[i][2])

    res = visit(covers)
    print(num, len(points), [g[1] for g in covers], nodes, res, flush=True)
    return res


if __name__ == "__main__":
    pts = [
        tuple(map(int, l.split()))
        for l in (Path(__file__).resolve().parents[1] / "points.txt")
        .read_text()
        .splitlines()
    ]
    for i, v in enumerate(P):
        edge = sub(P[(i + 1) % 5], v)
        assert all(det(edge, sub(w, v)) > 0 for w in P if w not in [v, P[(i + 1) % 5]])
        assert all(det(edge, sub(w, v)) > 0 for w in pts)
    assert solve(pts[:1], 6201)
    assert solve(pts, 10000)
    assert not solve(pts, 6201)
    # Exact inherited 35-degree constants using sin/cos alternating series.
    x = F(35, 180) * F(31415926, 10**7)
    t = (x - x**3 / 6 + x**5 / 120 - x**7 / 5040) / (
        1 - x * x / 2 + x**4 / 24 - x**6 / 720 + x**8 / 40320
    )
    h = F(3152, 10000)
    assert max(F(7002, 10000), 2 * h / (1 - h * h)) < t
