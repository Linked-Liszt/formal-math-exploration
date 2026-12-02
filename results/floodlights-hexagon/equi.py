"""Exact polyhedral certificates in oblique unit coordinates at 60 degrees."""

from itertools import combinations
from functools import lru_cache
from pathlib import Path
import json

ROOT = ((0, 0, 0, 1), (1, 0, 0, 1), (1, 1, 0, 2), (1, 1, 1, 3))
ALL = (1 << 64) - 1


def mid(a, b):
    from math import gcd

    *xyz, d = [a[i] * b[3] + b[i] * a[3] for i in range(3)] + [2 * a[3] * b[3]]
    g = gcd(*xyz, d)
    return tuple(c // g for c in xyz + [d])


def split(box, i, j):
    m = mid(box[i], box[j])
    return tuple(tuple(m if h == k else p for h, p in enumerate(box)) for k in (i, j))


def system(aims):
    # Each row gives normal (a,b) and RHS coefficients on (x,y,z,1).
    rows = [
        (1, 0, (0, 0, 0, 0)),
        (0, 1, (0, 0, 0, 0)),
        (-1, -1, (0, 0, 0, -1)),
        (1, 1, (1, 0, 0, 0)),
        (-1, 0, (0, 1, 0, -1)),
        (0, -1, (0, 0, 1, -1)),
    ]
    origins = [
        ((1, 0, 0, 0), (0, 0, 0, 0)),
        ((0, -1, 0, 1), (0, 0, 0, 0)),
        ((0, -1, 0, 1), (0, 1, 0, 0)),
        ((0, 0, 1, 0), (0, 0, -1, 1)),
        ((0, 0, 0, 0), (0, 0, -1, 1)),
        ((0, 0, 0, 0), (1, 0, 0, 0)),
    ]
    for (u, v), (X, Y) in zip(aims, origins):
        # det(start,p-apex)<0 or det(end,p-apex)>0.
        for a, b in ((v, -u), (-u - 2 * v, u - v)):
            rows.append((a, b, tuple(a * x + b * y for x, y in zip(X, Y))))
    return rows


def mask(h):
    if h < 6:
        return ALL
    i, s = divmod(h - 6, 2)
    return sum(1 << k for k in range(64) if (k >> i) & 1 == s)


MASKS = [mask(h) for h in range(18)]


@lru_cache(maxsize=256)
def obstructions(aims):
    rows = system(aims)

    def det(i, j):
        a, b, _ = rows[i]
        c, d, _ = rows[j]
        return a * d - b * c

    coeff = {}
    for count in (2, 3):
        for inds in combinations(range(18), count):
            if inds[-1] < 6:
                continue
            m = ALL
            for i in inds:
                m &= MASKS[i]
            if not m:
                continue
            if count == 2:
                i, j = inds
                if det(i, j):
                    continue
                a, b, _ = rows[i]
                c, d, _ = rows[j]
                if a * c + b * d >= 0:
                    continue
                weights = (abs(c or d), abs(a or b))
            else:
                i, j, k = inds
                ds = (det(j, k), det(k, i), det(i, j))
                if min(ds) <= 0 <= max(ds):
                    continue
                weights = tuple(map(abs, ds))
            form = tuple(
                sum(w * rows[i][2][k] for i, w in zip(inds, weights)) for k in range(4)
            )
            coeff[form] = coeff.get(form, 0) | m
    return sorted(coeff.items(), key=lambda fm: -fm[1].bit_count())


def certifies(box, aims):
    assert len(aims) == 6 and all(len(a) == 2 and a != (0, 0) for a in aims)
    left = ALL
    for (a, b, c, d), m in obstructions(aims):
        if left & m and all(a * x + b * y + c * z + d * s >= 0 for x, y, z, s in box):
            left &= ~m
            if not left:
                return True
    return False


def replay(path):
    tree = json.loads(path.read_text())
    menu = [tuple(map(tuple, a)) for a in tree["menu"]]

    def walk(box, node):
        if isinstance(node, int):
            assert node >= 0 and certifies(box, menu[node])
            return 1
        i, j, l, r = node
        assert 0 <= i < j < 4
        a, b = split(box, i, j)
        return walk(a, l) + walk(b, r)

    print("equiangular simplex leaves", walk(ROOT, tree["tree"]))


if __name__ == "__main__":
    replay(Path(__file__).with_name("equi.json"))
