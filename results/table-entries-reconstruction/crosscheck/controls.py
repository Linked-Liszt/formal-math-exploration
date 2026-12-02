from collections import Counter
from itertools import combinations, groupby, product

def patterns(seq, size):
    # Encode the total order by the positions from smallest value to largest.
    return Counter(tuple(sorted(range(size), key=c.__getitem__))
                   for c in combinations(seq, size))

for n in [11, 12]:
    suffix = tuple(range(8, n))
    p = (1, 3, 0, 2, 6, 4, 7, 5) + suffix
    q = (2, 0, 3, 1, 5, 7, 4, 6) + suffix
    assert p != q and sorted(p) == sorted(q) == list(range(n))
    assert patterns(p, 4) == patterns(q, 4)
    assert patterns(p, 5) != patterns(q, 5)

def profile(points):
    return sorted(abs(a - b) for a, b in combinations(points, 2))

a = {0, 3, 17, 19, 25, 30}
b = {0, 3, 5, 16, 22, 30}
assert a not in (b, {30 - i for i in b}) and profile(a) == profile(b)
assert profile(a) != profile(b ^ {5, 6})

ruler = {0,1,2,3,8,12,14,18,21,26,28,31,35,39,44,47,50,54,55,56}
def valid(points):
    return len(points) == 20 and max(Counter(profile(points)).values()) <= 5

assert valid(ruler) and max(ruler) - min(ruler) == 56
assert not valid(ruler ^ {8, 4})
print("Witnesses and mutations passed")

def clues(rows):
    cols = [tuple(len(list(group)) for bit, group in groupby((r >> j) & 1 for r in rows) if bit)
            for j in (0, 1)]
    return tuple(r.bit_count() for r in rows), tuple(cols)

assert clues([1, 2]) == clues([2, 1])
for n, expected in enumerate((1,4,14,52,210,816,3206,12536,48962)):
    groups = Counter(clues(rows) for rows in product(range(4), repeat=n))
    count = sum(k == 1 for k in groups.values())
    assert count == expected
    print(n, count)
