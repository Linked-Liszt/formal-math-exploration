"""Check the equiangular tree by vertex slacks, and the fixed aperture by vertical sections."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
import json
from literal import HERE, cross, minus, rotated_windows


def oblique_tree():
    d = json.loads((HERE / "equi.json").read_text())

    # Index the two illuminated normals per lamp, then enumerate short lists
    # of dark choices with positive weights. Test them directly at vertices.
    @lru_cache(None)
    def candidates(idx):
        normals = []
        assert len(d["menu"][idx]) == 6
        for u, v in d["menu"][idx]:
            assert u or v
            normals.extend([(-v, u), (u + 2 * v, v - u)])
        cov = []
        for k in (1, 2, 3):
            for ids in combinations(range(12), k):
                if len({j // 2 for j in ids}) < k:
                    continue
                ns = [normals[j] for j in ids]
                if k == 1:
                    proposals = [(1,)]
                elif k == 2:
                    # Perpendicular to one of the three edge directions (or zero).
                    proposals = []
                    for t in ((0, 1), (1, 0), (1, -1)):
                        a, b = (sum(x * y for x, y in zip(n, t)) for n in ns)
                        if a * b < 0:
                            proposals.append((abs(b), abs(a)))
                else:
                    a, b, c = ns
                    ws = [cross(b, c), cross(c, a), cross(a, b)]
                    proposals = (
                        [tuple(map(abs, ws))] if min(ws) > 0 or max(ws) < 0 else []
                    )
                for ws in set(proposals):
                    cov.append(
                        (
                            ids,
                            ws,
                            sum(
                                1 << s
                                for s in range(64)
                                if all((s >> (j // 2)) % 2 == j % 2 for j in ids)
                            ),
                        )
                    )
        return normals, cov

    @lru_cache(None)
    def allowed(idx, corner):
        n, cov = candidates(idx)
        x, y, z, h = corner
        p = [(x, 0), (h - y, 0), (h - y, y), (z, h - z), (0, h - z), (0, x)]
        slacks = [
            [a * (u - p[j // 2][0]) + b * (v - p[j // 2][1]) for u, v in p]
            for j, (a, b) in enumerate(n)
        ]
        return {
            i
            for i, (ids, ws, _) in enumerate(cov)
            if all(
                sum(w * slacks[j][k] for j, w in zip(ids, ws)) >= 0 for k in range(6)
            )
        }

    def walk(node, verts):
        if isinstance(node, int):
            assert 0 <= node < len(d["menu"])
            patterns = 0
            for i in set.intersection(*(allowed(node, v) for v in verts)):
                patterns |= candidates(node)[1][i][2]
            assert patterns == (1 << 64) - 1
            return 1
        a, b, l, r = node
        assert 0 <= a < b < 4
        from math import lcm, gcd

        p, q = verts[a], verts[b]
        h = lcm(p[3], q[3])
        mid = [i * (h // p[3]) + j * (h // q[3]) for i, j in zip(p[:3], q[:3])] + [
            2 * h
        ]
        g = gcd(*mid)
        mid = tuple(v // g for v in mid)
        return sum(
            walk(child, [mid if i == which else v for i, v in enumerate(verts)])
            for child, which in [(l, a), (r, b)]
        )

    print(
        "vertex-slack leaves",
        walk(d["tree"], [(0, 0, 0, 1), (1, 0, 0, 1), (1, 1, 0, 2), (1, 1, 1, 3)]),
        flush=True,
    )


def section_cover(poly, starts, t):
    # Oriented lines a*x+b*y+c >= 0. Check interval unions on vertical lines.
    assert len(poly) == len(starts) == 6 and all(u or v for u, v in starts)
    assert 0 < t < 1

    def form(p, direction, sgn):
        x, y = direction
        return -sgn * y, sgn * x, sgn * (y * p[0] - x * p[1])

    hull = [form(v, minus(w, v), 1) for v, w in zip(poly, poly[1:] + poly[:1])]
    wedges = []
    for p, (u, v) in zip(poly, starts):
        a, b = t.numerator, t.denominator
        wedges.append([form(p, (u, v), 1), form(p, (b * u - a * v, a * u + b * v), -1)])
    lines = hull + sum(wedges, [])
    left, right = min(p[0] for p in poly), max(p[0] for p in poly)
    cuts = {Q(p[0]) for p in poly}
    for a, b, c in lines:
        if b == 0 and a:
            cuts.add(Q(-c, a))
    for (a, b, c), (d, e, f) in combinations(lines, 2):
        if a * e != b * d:
            cuts.add(Q(b * f - c * e, a * e - b * d))
    cuts = sorted(x for x in cuts if left <= x <= right)
    for low, high in zip(cuts, cuts[1:]):
        x = (low + high) / 2

        def bounds(planes, bot, top):
            for a, b, c in planes:
                k = -a * x - c
                if b > 0:
                    bot = max(bot, k / b)
                elif b < 0:
                    top = min(top, k / b)
                elif k > 0:
                    return 1, 0
            return bot, top

        bot, top = bounds(hull, min(y for _, y in poly), max(y for _, y in poly))
        reach = bot
        for l, r in sorted(bounds(w, bot, top) for w in wedges):
            if l <= reach:
                reach = max(reach, r)
        if reach < top:
            return False
    return True


def fixed():
    d = json.loads((HERE / "aperture.json").read_text())
    p = d["vertices"]
    pts = d["points"]
    upper = Q(*d["upper"])
    lower = Q(*d["tangent"])
    assert upper == Q(53602, 100000) and lower == Q(5355, 10000)
    assert section_cover(p, d["starts"], upper)
    assert not section_cover(p, d["starts"], lower)

    def tree(masks):
        if len(masks) == 1:
            return (masks[0], 1, None)
        k = len(masks) // 2
        a, b = tree(masks[:k]), tree(masks[k:])
        return (a[0] | b[0], len(masks), (a, b))

    trees = []
    for k, v in enumerate(p):
        e = minus(p[(k + 1) % 6], v)
        assert all(
            cross(e, minus(w, v)) > 0 for w in p if w != v and w != p[(k + 1) % 6]
        )
        order, opts = rotated_windows([minus(w, v) for w in pts], e, lower)
        prefixes = [0]
        for i in order:
            prefixes.append(prefixes[-1] | (1 << i))
        trees.append(tree([prefixes[r] ^ prefixes[l] for l, r in opts]))
    full = (1 << len(pts)) - 1

    def possible(nodes):
        m = 0
        for mask, _, _ in nodes:
            m |= mask
        if m != full:
            return False
        k = max(range(6), key=lambda j: nodes[j][1])
        kids = nodes[k][2]
        return kids is None or any(
            possible(nodes[:k] + [c] + nodes[k + 1 :]) for c in kids
        )

    assert not possible(trees)
    print(
        "aperture bracket passed;",
        len(pts),
        "targets;",
        len(set(map(tuple, pts))),
        "distinct",
    )


if __name__ == "__main__":
    fixed()
    oblique_tree()
