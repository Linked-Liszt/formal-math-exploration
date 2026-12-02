"""Exact coordinate-direction tests for Dulio and Peri, Definitions 1–3."""
from collections import Counter
from itertools import combinations, product


def sites(box):
    a, b, c, d = box
    return set(product(range(a, b + 1), range(c, d + 1)))


def inside(inner, outer):
    a, b, c, d = inner
    A, B, C, D = outer
    return A <= a <= b <= B and C <= c <= d <= D


def free_corners(box, other):
    a, b, c, d = other
    l, r, t, u = box
    return all(((x < a or x > b) and c < y < d)
               or ((y < c or y > d) and a < x < b)
               for x, y in product((l, r), (t, u)))


def classify(points):
    """Enumerate every filled inscribed piece and retain its inclusion maxima."""
    if not points:
        return True, False, []
    xs, ys = zip(*points)
    l, r, t, u = min(xs), max(xs), min(ys), max(ys)
    pieces = []
    covered = set()
    for a, b in combinations(range(l, r + 1), 2):
        for c, d in combinations(range(t, u + 1), 2):
            box = a, b, c, d
            if any((x < a or b < x) and (y < c or d < y) for x, y in points):
                continue
            part = sites(box)
            if part <= points:
                pieces.append(box)
                covered.update(part)
    for box in ([(l, r, y, y) for y in range(t, u + 1) if l < r]
                + [(x, x, t, u) for x in range(l, r + 1) if t < u]):
        part = sites(box)
        if part <= points:
            covered.update(part)
            pieces.append(box)
    maxima = sorted(p for p in pieces if not any(p != q and inside(p, q) for q in pieces))
    rectangles = [p for p in maxima if p[0] < p[1] and p[2] < p[3]]
    weak = covered == points
    strict = weak and bool(rectangles) and all(free_corners(p, q) and free_corners(q, p)
                                              for p, q in combinations(rectangles, 2))
    return weak, strict, maxima


def counts(E, F):
    dist = []
    for axis in (1, 0):
        e = Counter(p[axis] for p in E)
        f = Counter(p[axis] for p in F)
        dist.append(sum(abs(e[k] - f[k]) for k in e.keys() | f.keys()))
    return len(E ^ F), *dist


def rows(intervals):
    return {(x, y) for y, (a, b) in enumerate(intervals) for x in range(a, b + 1)}


def examples():
    fig2 = rows([(5, 5), (4, 7), (4, 7), (3, 8), (3, 8), (1, 12), (0, 14),
                 (1, 12), (1, 12), (3, 8), (3, 8), (4, 7), (5, 5), (5, 5)])
    fig3 = rows([(0, 3), (1, 1), (1, 1), (0, 3), (1, 1)])
    fig4 = sites((0, 2, 0, 3)) | sites((8, 11, 0, 3))
    fig11 = rows([(2, 5), (0, 7), (0, 7), (2, 5), (0, 7), (0, 7), (0, 7)])
    fig12 = rows([(3, 3), (3, 5), (3, 5), (0, 7), (0, 7), (2, 7), (3, 5), (3, 5)])
    for number, points in [(3, fig3), (4, fig4), (11, fig11), (12, fig12)]:
        weak, strict, maxima = classify(points)
        assert weak
        assert any(a < b and c < d for a, b, c, d in maxima) == (number != 3)
        print("Figure", number, "inscribable;", "strict:", strict)
    E = rows([(1, 2), (0, 2), (0, 2)])
    F = rows([(3, 4), (3, 4), (2, 4), (0, 4), (0, 4)])
    for points, strict in [(fig2, True), (E, False), (F, False)]:
        weak, actual, maxima = classify(points)
        assert weak and actual == strict, maxima
        print("Source example:", len(points), "sites; strictly inscribable:", actual, maxima)
    assert counts(E, F) == (23, 11, 11)
    print("Figure 14 (symmetric difference, row error, column error):", counts(E, F))


def check_fig9_reading():
    """Extra diagnostic for the 3-direction picture; y increases upwards."""
    points = rows([(4, 5), (3, 7), (2, 9), (1, 12), (0, 13), (0, 14), (1, 15),
                   (1, 15), (2, 15), (2, 16), (3, 16), (3, 17), (4, 17),
                   (5, 18), (6, 18), (7, 17), (9, 16), (11, 15), (13, 14)])
    polygons = [[(0, 4), (13, 4), (15, 6), (15, 17), (12, 17), (0, 5)],
                [(0, 4), (13, 4), (14, 5), (14, 18), (13, 18), (0, 5)]]

    def det(u, v):
        return u[0] * v[1] - u[1] * v[0]

    def sub(u, v):
        return u[0] - v[0], u[1] - v[1]

    for poly in polygons:
        edges = [sub(q, p) for p, q in zip(poly, poly[1:] + poly[:1])]
        assert set(poly) <= points
        for i, (dx, dy) in enumerate(edges):
            assert dx == 0 or dy == 0 or dx == dy
            assert det(edges[i-1], edges[i]) > 0
            # The opposite open cone at the corner misses the entire set.
            assert all(det(edges[i-1], sub(z, poly[i])) >= 0
                       or det(edges[i], sub(z, poly[i])) >= 0 for z in points)
        filled = {z for z in product(range(19), repeat=2)
                  if all(det(edge, sub(z, p)) >= 0 for p, edge in zip(poly, edges))}
        assert filled <= points

    # Every allowed polygon is cut out by bounds on x, y and x-y.
    # Any such polygon containing both hexagons must contain the missing site.
    missing = (15, 18)
    assert missing not in points and min(points) == (0, 4)
    vertices = polygons[0] + polygons[1]
    for f in (lambda p: p[0], lambda p: p[1], lambda p: p[0] - p[1]):
        assert min(map(f, vertices)) <= f(missing) <= max(map(f, vertices))
    print("Figure 9 reading: incompatible inscribed hexagons share the extreme vertex (0,4)")


def check_pair(label, E, F, expected):
    for name, points in [("E", E), ("F", F)]:
        weak, strict, maxima = classify(points)
        assert weak and strict, (name, maxima)
        print(label, name, "maximal pieces:", maxima)
    d, r, c = counts(E, F)
    assert (d, r, c) == expected and d > r + c
    print(label, "symmetric difference", d, ">", r, "+", c)


def unpack(mask, width):
    return {(i % width, i // width) for i in range(mask.bit_length()) if mask >> i & 1}


if __name__ == "__main__":
    examples()
    check_fig9_reading()
    E = rows([(1, 2), (0, 2)])
    F = rows([(3, 3), (1, 3), (0, 3)])
    check_pair("Small candidate", E, F, (9, 5, 3))
    check_pair("One changed row and column", unpack(630, 4), unpack(4074, 4), (7, 3, 3))
    e = sites((6, 10, 0, 11)) | sites((0, 11, 6, 10))
    f = sites((12, 16, 0, 18)) | sites((6, 17, 6, 17)) | sites((0, 18, 12, 16))
    check_pair("Rectangle-only candidate", e, f, (239, 119, 119))
