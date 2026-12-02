"""Replay rational hexagon box certificates. Coordinates and rays are integers."""

from math import gcd
from itertools import product
from pathlib import Path
import json
from verify import det, dot, sub


def hull(points):
    def chain(points):
        h = []
        for p in points:
            while len(h) >= 2 and det(sub(h[-1], h[-2]), sub(p, h[-2])) <= 0:
                h.pop()
            h.append(p)
        return h[:-1]

    p = sorted(set(points))
    return chain(p) + chain(p[::-1])


def clip(poly, a, b, c):
    out = []
    for u, v in zip(poly, poly[1:] + poly[:1]):
        h = a * u[0] + b * u[1] - c * u[2]
        k = a * v[0] + b * v[1] - c * v[2]
        if h >= 0:
            out.append(u)
        if h * k < 0:
            p = [abs(k) * x + abs(h) * y for x, y in zip(u, v)]
            g = gcd(*p)
            out.append(tuple(x // g for x in p))
    return out


def interior(poly):
    if len(poly) < 3:
        return False
    a = poly[0]
    dirs = [(b[0] * a[2] - a[0] * b[2], b[1] * a[2] - a[1] * b[2]) for b in poly[1:]]
    v = next((v for v in dirs if v != (0, 0)), (0, 0))
    return any(det(u, v) for u in dirs)


def covers(vertices, radius, starts, tangent=(57735, 100000)):
    # The first two vertices are fixed, leaving precisely eight free coordinates.
    boxes = [
        [(x + dx, y + dy) for dx, dy in product((-r, r), repeat=2)]
        for i, (x, y) in enumerate(vertices)
        for r in [radius if i >= 2 else 0]
    ]
    poly = [(x, y, 1) for x, y in hull([p for B in boxes for p in B])]
    if not interior(poly):
        return False
    dark = [poly]
    for B, (u, v) in zip(boxes, starts):
        # Rotate (u,v) through arctan(57735/100000) < pi/6.
        assert u or v
        num, den = tangent
        U, V = den * u - num * v, num * u + den * v
        assert 0 < num < den and 3 * num**2 < den**2
        parts = []
        for a, b in ((v, -u), (-V, U)):
            c = min(a * x + b * y for x, y in B)
            for piece in dark:
                q = clip(piece, a, b, c)
                if interior(q):
                    parts.append(q)
        dark = parts
    return not dark


def replay():
    records = json.loads(Path(__file__).with_name("boxes.json").read_text())
    nbox = 0
    for vertices, r, aims in records:
        assert len(vertices) == 6 and len(set(map(tuple, vertices))) == 6
        assert all(
            det(sub(vertices[(i + 1) % 6], v), sub(w, v)) > 0
            for i, v in enumerate(vertices)
            for w in vertices
            if w not in (v, vertices[(i + 1) % 6])
        )
        if r:
            assert len(aims) == 6 and r > 0 and covers(vertices, r, aims)
            nbox += 1
        else:
            i = aims
            a = sub(vertices[(i + 1) % 6], vertices[i])
            b = sub(vertices[i - 1], vertices[i])
            assert dot(a, b) > 0 and 3 * det(a, b) ** 2 <= dot(a, b) ** 2
    print(
        nbox,
        "eight-dimensional boxes and",
        len(records) - nbox,
        "full corners verified",
    )


if __name__ == "__main__":
    replay()
