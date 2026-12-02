"""Coordinate-frame cross-check in the published six-column, five-row box.

Disk-backed buckets, one polygon prefix at a time. Expected RAM under 100 MB.
"""

import sqlite3
from itertools import combinations
from verify import hull, fill, norm, neg, profile, explanation
from math import gcd

width, height = 6, 5
db = sqlite3.connect("box6x5.sqlite")
db.execute("DROP TABLE IF EXISTS shapes")
db.execute("CREATE TABLE shapes(g BLOB, mask INTEGER PRIMARY KEY)")
db.execute("CREATE INDEX by_g ON shapes(g)")


def grow(rows, pts):
    if pts:
        h = hull(pts)
        if len(h) >= 3:
            # Equality to the full lattice-point count by Pick.
            edges = zip(h, h[1:] + h[:1])
            count2 = 2 + sum(
                x * v - y * u + gcd(u - x, v - y) for (x, y), (u, v) in edges
            )
            if count2 != 2 * len(pts):
                return
            if rows[-1] and min(x for x, y in pts) == 0:
                mx = max(x for x, y in pts)
                mask = sum(1 << (width * y + x) for x, y in pts)
                rev = sum(1 << (width * (len(rows) - 1 - y) + mx - x) for x, y in pts)
                if mask <= rev:
                    g = profile(pts)
                    key = bytes(
                        g[i, j]
                        for i in range(1 - width, width)
                        for j in range(1 - height, height)
                    )
                    db.execute("INSERT INTO shapes VALUES (?,?)", (key, mask))
        elif len(h) == 2:
            (x, y), (u, v) = h
            if gcd(u - x, v - y) + 1 != len(pts):
                return
    j = len(rows)
    if j == height:
        return
    if j:
        grow(rows + [()], pts)
    for l in range(width):
        for r in range(l, width):
            row = tuple((x, j) for x in range(l, r + 1))
            grow(rows + [row], pts + row)


grow([], ())
db.commit()
print(
    "total translation/point-reflection classes",
    db.execute("SELECT COUNT(*) FROM shapes").fetchone()[0],
)
sizes = {}
for key, n in db.execute("SELECT g, COUNT(*) FROM shapes GROUP BY g HAVING COUNT(*)>1"):
    masks = [row[0] for row in db.execute("SELECT mask FROM shapes WHERE g=?", (key,))]
    for a, b in combinations(masks, 2):
        a, b = [
            {(j % width, j // width) for j in range(width * height) if (m >> j) & 1}
            for m in (a, b)
        ]
        assert fill(hull(a)) == a and fill(hull(b)) == b and profile(a) == profile(b)
        assert norm(b) not in (norm(a), norm(neg(a))) and explanation(a, b) is not None
        sizes[len(a), n] = 1 + sizes.get((len(a), n), 0)
print("number of pairs by (points, bucket size)", sizes)
