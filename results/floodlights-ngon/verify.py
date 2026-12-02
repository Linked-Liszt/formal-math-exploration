"""Exact integer verifier. Run with Python 3 from any directory."""

from functools import cmp_to_key
from pathlib import Path

P = [
    (781793, -322445),
    (467830, 262980),
    (-112190, 61386),
    (-53778, -418009),
    (235405, -648605),
]


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def options(origin, points, numerator, denominator):
    rays = [sub(p, origin) for p in points]

    def compare(i, j):
        c = cross(rays[i], rays[j])
        return (c < 0) - (c > 0)

    order = sorted(range(len(points)), key=cmp_to_key(compare))
    # Each prefix records exactly the points before the indexed ray.
    prefix = [0]
    for j in order:
        prefix.append(prefix[-1] | (1 << j))
    end = 0
    stops = []
    for start, i in enumerate(order):
        end = max(end, start)
        while end < len(order):
            b = rays[order[end]]
            if dot(rays[i], b) <= 0 or denominator * cross(
                rays[i], b
            ) > numerator * dot(rays[i], b):
                break
            end += 1
        stops.append(end)
    return prefix, stops


def exclusion(points, numerator=6201, denominator=10000):
    lights = [options(v, points, numerator, denominator) for v in P]
    count = len(points)
    full = (1 << count) - 1
    nodes = 0

    def search(box):
        nonlocal nodes
        nodes += 1
        possible = 0
        for (lo, hi), (prefix, stops) in zip(box, lights):
            possible |= prefix[stops[hi]] ^ prefix[lo]
        if possible != full:
            return True
        i = max(range(5), key=lambda j: box[j][1] - box[j][0])
        lo, hi = box[i]
        if lo == hi:
            return False
        mid = (lo + hi) // 2
        return all(
            search(box[:i] + [(x, y)] + box[i + 1 :])
            for x, y in [(lo, mid), (mid + 1, hi)]
        )

    return search([(0, count - 1)] * 5), nodes


def check_pentagon():
    points = [
        tuple(map(int, row.split()))
        for row in Path(__file__).with_name("points.txt").read_text().splitlines()
    ]
    for i, v in enumerate(P):
        e = sub(P[(i + 1) % 5], v)
        for q in points + [P[(i + k) % 5] for k in (2, 3, 4)]:
            assert cross(e, sub(q, v)) > 0
    assert not exclusion(points[:1])[0]
    assert not exclusion(points, 1, 1)[0]
    excluded, nodes = exclusion(points)
    assert excluded
    print(
        f"{len(points)} interior points, {nodes} index boxes: no cover at atan(6201/10000)"
    )


# Scaled by 100: all coordinates below are integers in the same units.
ANCHORED_POLYGON = [
    (11200, -4600),
    (2700, 10400),
    (-10100, 4400),
    (-10900, -2700),
    (-800, -12700),
]
ANCHORED_POINTS = [
    (10454, -3325),
    (-686, -11770),
    (1356, -1023),
    (3428, 9058),
    (-10251, 1820),
    (-569, -12243),
    (2529, 10079),
    (10701, -4577),
    (-9748, 4289),
    (-10659, -2798),
    (542, 75),
    (782, -4096),
    (-596, 8167),
    (-3442, -9111),
    (4466, -1646),
    (2425, 8321),
    (684, -2193),
    (4215, 1560),
    (-5196, -3381),
    (4348, -7506),
    (-3194, 1947),
    (1130, 968),
    (-5138, -3963),
]


def check_anchored():
    from itertools import product

    Q = ANCHORED_POLYGON
    X = ANCHORED_POINTS
    # tan(pi/5)^2 = 5-2 sqrt(5) < (72655/100000)^2.
    from fractions import Fraction as F

    s = F(72655, 100000)
    assert 0 < 5 - s * s and (5 - s * s) ** 2 < 20
    choices = []
    for i, v in enumerate(Q):
        edge = sub(Q[(i + 1) % 5], v)
        assert all(
            cross(edge, sub(x, v)) > 0 for x in X + [Q[(i + k) % 5] for k in (2, 3, 4)]
        )
        masks = []
        for w in Q:
            if w == v:
                continue
            u = sub(w, v)
            for sign in (-1, 1):
                mask = 0
                for j, x in enumerate(X):
                    z = sub(x, v)
                    if 0 <= 100000 * sign * cross(u, z) <= 72655 * dot(u, z):
                        mask |= 1 << j
                masks.append(mask)
        choices.append(masks)
    assert all(
        (a | b | c | d | e) != (1 << len(X)) - 1 for a, b, c, d, e in product(*choices)
    )
    print("23 points exclude all 32768 vertex-ray aimings at atan(72655/100000).")


if __name__ == "__main__":
    import mesh
    from large import check_polygon, check_constants

    check_pentagon()
    check_anchored()
    for n in (mesh.N, mesh.N + 1):
        check_polygon(n)
    for n in (70000, 70001):
        check_polygon(n, paper=True)
        check_constants(n)
    mesh.check()
