"""Group completed Newton-polygon hits using simultaneous integral frames."""

import sys

from audit import factors
from verify import hull, fill, neg, profile, sub, norm
from math import gcd


def egcd(a, b):
    r, s, t, u = 1, 0, 0, 1
    while b:
        q = a // b
        a, b = b, a % b
        r, s = s, r - q * s
        t, u = u, t - q * u
    return r, t


def shapes(a, b):
    a = hull(a)
    for j, v in enumerate(a):
        for sign in (1, -1):
            ex, ey = sub(a[(j + sign) % len(a)], v)
            g = gcd(ex, ey)
            ex, ey = ex // g, ey // g
            r, s = egcd(abs(ex), abs(ey))
            r = r if ex >= 0 else -r
            s = s if ey >= 0 else -s
            dx, dy = sub(a[(j - sign) % len(a)], v)
            k = (r * dx + s * dy) // (sign * (ex * dy - ey * dx))

            def transform(pts):
                mapped = []
                for x, y in pts:
                    y1 = sign * (ex * y - ey * x)
                    mapped.append((r * x + s * y - k * y1, y1))
                return min(
                    tuple(sorted(norm(mapped))), tuple(sorted(norm(neg(mapped))))
                )

            yield transform(a), transform(b)


def pairkey(a, b):
    return min(min(shapes(a, b)), min(shapes(b, a)))


def vertices(line):
    v = list(map(int, line.split()))
    return list(zip(v[::2], v[1::2]))


if __name__ == "__main__":
    # Only retained hits are grouped. Keep a representative to check exactly.
    reps = {}
    for file in sys.argv[1:]:
        with open(file) as f:
            for row in f:
                a, b = vertices(row), vertices(next(f))
                p, q = vertices(next(f)), vertices(next(f))
                key = pairkey(a, b)
                reps.setdefault(key, (a, b, p, q))
    print("classes", len(reps), flush=True)
    for a, b, p, q in reps.values():
        A, B = fill(a), fill(b)
        assert profile(A) == profile(B) and norm(A) not in (norm(B), norm(neg(B)))
        sol = factors(A, B)
        print(len(A), sorted(map(len, sol)) if sol else "RECHECK", a, b, flush=True)
