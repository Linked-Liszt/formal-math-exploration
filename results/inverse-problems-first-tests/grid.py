"""Exact four-site grid census. Integer arithmetic, single process."""

from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter

edges = list(combinations(range(4), 2))
relabels = [
    tuple(edges.index(tuple(sorted((p[i], p[j])))) for i, j in edges)
    for p in permutations(range(4))
]


def orbit(word):
    return {tuple(word[i] for i in p) for p in relabels}


def assignments():
    todo = set(permutations(range(6)))
    while todo:
        p = min(todo)
        copies = orbit(p)
        todo -= copies
        bad = any(set(edges[t[0]]) & set(edges[t[5]]) for t in copies)
        yield p, bad


trials = list(assignments())
assert len(trials) == 30


@lru_cache(None)
def classify(d):
    original = orbit(d)
    fail = ambiguous = False
    for p, bad in trials:
        word = tuple(d[i] for i in p)
        a, b, c, d12, d13, d23 = word
        u, v, w = a + b - d12, a + c - d13, b + c - d23
        det = 8 * a * b * c + 2 * u * v * w - 2 * (a * w * w + b * v * v + c * u * u)
        if det == 0:
            fail |= bad
            if (
                word not in original
                and min(4 * a * b - u * u, 4 * a * c - v * v, 4 * b * c - w * w) >= 0
            ):
                ambiguous = True
    return len(set(d)) == 6, fail, ambiguous


def census(n):
    count = Counter()
    for points in combinations(product(range(n + 1), repeat=2), 4):
        d = tuple(
            (points[i][0] - points[j][0]) ** 2 + (points[i][1] - points[j][1]) ** 2
            for i, j in edges
        )
        count[classify(d)] += 1
    print(n, sorted(count.items()), flush=True)
    return count


if __name__ == "__main__":
    for n in (3, 4, 5, 6):
        census(n)
