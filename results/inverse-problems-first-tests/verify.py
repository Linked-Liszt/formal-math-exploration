"""Exact verifier. Direct witness checks need only Python. --all also needs numpy."""

from itertools import combinations, permutations

from math import prod, comb
import sys


def determinant(a):
    if not a:
        return 1
    return sum(
        (-1) ** i * x * determinant([row[:i] + row[i + 1 :] for row in a[1:]])
        for i, x in enumerate(a[0])
        if x
    )


def check_spectrum(a, multiplicities):
    n = len(a)
    assert sum(multiplicities.values()) == n
    for x in range(n + 1):
        b = [[x * (i == j) - v for j, v in enumerate(row)] for i, row in enumerate(a)]
        assert determinant(b) == prod(
            (x - root) ** m for root, m in multiplicities.items()
        )


def witnesses():
    a = [
        [2 if i == j < 3 else int(i != j and max(i, j) >= 3) for j in range(5)]
        for i in range(5)
    ]
    check_spectrum(a, {-1: 2, 2: 2, 4: 1})
    b = [
        [-1, 1, 0, 0, 1, 0, 0, 1],
        [1, -1, 0, 0, 1, 0, 0, 1],
        [0, 0, 0, 0, 1, 0, 0, 1],
        [0, 0, 0, 0, 1, 0, 0, 1],
        [1, 1, 1, 1, 0, 0, 0, 2],
        [0, 0, 0, 0, 0, 2, 0, 1],
        [0, 0, 0, 0, 0, 0, 2, 1],
        [1, 1, 1, 1, 2, 1, 1, 5],
    ]
    assert b == list(map(list, zip(*b)))
    word = "01001001"
    assert all(bool(b[i][j]) == (word[j] == "1") for i, j in combinations(range(8), 2))
    check_spectrum(b, {-2: 2, 0: 3, 2: 2, 7: 1})
    points = [(0, 0), (0, 1), (0, 3), (1, 3)]
    edges = list(combinations(range(4), 2))
    d = [sum((v - w) ** 2 for v, w in zip(points[i], points[j])) for i, j in edges]
    assert d == [1, 9, 10, 4, 5, 1]
    checked = 0
    for p in permutations(range(6)):
        if not set(edges[p[0]]) & set(edges[p[-1]]):
            continue
        a, b, c, e, f, g = (d[i] for i in p)
        gram = [
            [2 * a, a + b - e, a + c - f],
            [a + b - e, 2 * b, b + c - g],
            [a + c - f, b + c - g, 2 * c],
        ]
        assert determinant(gram) != 0
        checked += 1
    assert checked == 576
    # Exact secular identities for the row-17 replay (all leaf weights squared).
    from fractions import Fraction as Q

    leaves = (-2, 0, 2)
    weights = [Q(15, 8), Q(9, 4), Q(15, 8)]
    for x in (-3, -1, 1, 3):
        assert x == sum(w / (x - a) for w, a in zip(weights, leaves))
    for old, diag, normsq, new in [(-1, -1, 4, (-3, 1)), (1, -1, 8, (-3, 3))]:
        assert all((x - old) * (x - diag) == normsq for x in new)
    print(
        "Graph characteristic polynomials and repeated-distance control passed.",
        flush=True,
    )


def everything():
    import graphs, grid, moments, centers
    import json
    from pathlib import Path

    graphs.main()
    certs = json.loads(Path(__file__).with_name("minors.json").read_text())
    for F in range(6, 13):
        rows, cols, det = moments.run(F)
        assert certs[str(F)] == dict(rows=list(map(list, rows)), columns=cols, det=det)
    expected = [
        (184, 1534, 1748, 398, 112),
        (3136, 9068, 10450, 2210, 936),
        (21920, 35583, 41441, 8594, 4456),
        (99296, 109496, 128004, 26012, 15424),
    ]
    for n, want in zip(range(3, 7), expected):
        tally = grid.census(n)
        assert sum(tally.values()) == comb((n + 1) ** 2, 4)
        counts = [
            sum(
                v
                for (distinct, fails, amb), v in tally.items()
                if pred(distinct, fails, amb)
            )
            for pred in (
                lambda d, f, a: d,
                lambda d, f, a: f,
                lambda d, f, a: f or not d,
                lambda d, f, a: a,
                lambda d, f, a: d and a,
            )
        ]
        assert tuple(counts) == want, (counts, want)
    centers.chapter_control()
    for side in (6, 7):
        centers.search(side)


if __name__ == "__main__":
    witnesses()
    if "--all" in sys.argv:
        everything()
