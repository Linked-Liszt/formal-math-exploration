"""Independent comparison to every member of Example 1.2 in the cardinality range."""

import sys
from pathlib import Path

from verify import add, sub, hull
from audit import collision_groups
from structured_audit import pairkey


def published(limit):
    keys = {}
    for k in range(1, (limit // 3 - 1) // 2 + 1):
        smax = limit // (2 * k + 1)
        t = [(i, 0) for i in range(k + 1)] + [(i, 1) for i in range(k)]
        for w in range(1, smax):
            for h in range(1, smax):
                for lo in range(min(w, h) + 1):
                    for cut in range(min(w, h) + 1):
                        if lo == cut:
                            continue  # centrally symmetric
                        size = (w + 1) * (h + 1) - (
                            lo * (lo + 1) + cut * (cut + 1)
                        ) // 2
                        if size > smax:
                            continue
                        s = [
                            ((k + 1) * i + k * j, j - i)
                            for i in range(w + 1)
                            for j in range(h + 1)
                            if lo <= i + j <= w + h - cut
                        ]
                        assert len(s) == size
                        a = {add(p, q) for p in s for q in t}
                        b = {sub(p, q) for p in s for q in t}
                        keys[pairkey(hull(a), hull(b))] = len(a)
    return keys


if __name__ == "__main__":
    limit = int(sys.argv[1])
    found = {}
    for n in range(3, limit + 1):
        for key, rows in collision_groups(Path("hit" + str(n))):
            if len(rows) == 1:
                continue
            assert len(rows) == 2
            found[pairkey(rows[0][1], rows[1][1])] = n
    expected = published(limit)
    print(
        "observed",
        len(found),
        "template",
        len(expected),
        "unexpected",
        len(found.keys() - expected.keys()),
        "missing",
        len(expected.keys() - found.keys()),
    )
    for k in found.keys() - expected.keys():
        print("unexpected", k)
    assert found == expected
