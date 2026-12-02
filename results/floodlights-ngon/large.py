"""Exact integer vertices for the counterexample families and checks of the paper constants."""

from fractions import Fraction as F


def polygon(n, *, paper=False):
    assert n >= 5
    m = n**3 if paper else n**6
    scale = 4 * m * m

    def cluster(j, sign):
        # y = ±(1+t+t(1-t)/4), x=-4t, t=j/m
        return -16 * j * m, sign * (scale + 5 * j * m - j * j)

    lower = (n - 3) // 2
    upper = n - 3 - lower
    yield (-4 * scale, -2 * scale)
    for j in reversed(range(lower)):
        yield cluster(j, -1)
    yield ((2 if paper else 3) * scale, 0)
    for j in range(upper):
        yield cluster(j, 1)
    yield (-4 * scale, 2 * scale)


def check_polygon(n, *, paper=False):
    vertices = list(polygon(n, paper=paper))
    assert len(set(vertices)) == len(vertices) == n

    def turn(a, b, c):
        return (b[0] - a[0]) * (c[1] - b[1]) - (b[1] - a[1]) * (c[0] - b[0])

    for i in range(n):
        assert turn(vertices[i - 2], vertices[i - 1], vertices[i]) > 0


def check_constants(n):
    # The two opposite chains are graphs above and below the x-axis.
    s = F(3, 40)
    sin_lower = s - s**3 / 6
    assert 1 / (2 * sin_lower) < F(27, 4)
    assert 2 * sin_lower > F(14, 100)
    assert 3 * 49 * F(22, 7) * F(27, 4) / (2 * n) < F(3, 20) ** 2
    assert F(75, n) < F(1, 500)
    loss = s + F(3, 20)
    for x, k in [(F(1, 4), 1), (F(1, 2), 2)]:
        assert x - x**3 / 3 > k * loss + F(1, 500)


if __name__ == "__main__":
    import sys
    from mesh import N

    if len(sys.argv) == 2:
        count = int(sys.argv[1])
        if count < N:
            raise SystemExit(f"Counterexample theorem requires n >= {N}")
        for x, y in polygon(count):
            print(x, y)
        raise SystemExit
    for n in (70000, 70001):
        check_polygon(n, paper=True)
        check_constants(n)
    for n in (N, N + 1):
        check_polygon(n)
    print("Exact first even and odd polygons and threshold inequalities passed.")
