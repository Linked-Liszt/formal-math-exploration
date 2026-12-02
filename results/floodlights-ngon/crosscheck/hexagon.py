"""Test the distinct-apex triangulation proof strategy at 30 degrees."""

from itertools import product
from functools import cache
from random import Random


def fits(v, a, b):
    x, y = a[0] - v[0], a[1] - v[1]
    z, w = b[0] - v[0], b[1] - v[1]
    d = x * z + y * w
    return d > 0 and 3 * (x * w - y * z) ** 2 <= d * d


def test(p):
    @cache
    def options(i, j):
        if i + 1 == j:
            return {0}
        result = set()
        for k in range(i + 1, j):
            for t, u, v in [(i, k, j), (k, j, i), (j, i, k)]:
                if fits(p[t], p[u], p[v]):
                    for a, b in product(options(i, k), options(k, j)):
                        if not (a & b or (a | b) & (1 << t)):
                            result.add(a | b | (1 << t))
        return result

    return bool(options(0, 5))


if __name__ == "__main__":
    base = [(100, 0), (50, 87), (-50, 87), (-100, 0), (-50, -87), (50, -87)]
    rng = Random(20261129)
    count = 0
    first = None
    for _ in range(300):
        p = [(x + rng.randrange(-10, 11), y + rng.randrange(-10, 11)) for x, y in base]
        for i, (x, y) in enumerate(p):
            u, v = p[(i + 1) % 6]
            assert all(
                (u - x) * (b - y) > (v - y) * (a - x)
                for a, b in p
                if (a, b) not in [(x, y), (u, v)]
            )
        if test(p):
            count += 1
        elif first is None:
            first = p
    assert 0 < count < 300
    print(count, "triangulation covers out of 300; first failure", first)
