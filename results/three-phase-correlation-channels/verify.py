"""Enumerate every surjective labelled word through length six (<10 MB)."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product

channels = list(combinations_with_replacement(range(3), 2))

def data(s):
    n = len(s)
    tables = [Counter(zip(s, s[t:] + s[:t])) for t in range(n)]
    return tuple(tuple(table[c] for table in tables) for c in channels)

def collision(s, u, a, b):
    p, q = data(s), data(u)
    return Counter(s) == Counter(u) and len(set(s)) == 3 and p != q and p[a] == q[a] and p[b] == q[b]

# Independently discover minimum witness lengths for each fixed pair.
def search():
    found = {}
    for n in range(3, 7):
        words = [(s, tuple(sorted(s)), data(s)) for s in product(range(3), repeat=n) if len(set(s)) == 3]
        for pair in combinations(range(6), 2):
            if pair in found:
                continue
            a,b = pair
            seen = {}
            for s, counts, v in words:
                key = counts, v[a], v[b]
                if key in seen and seen[key][1] != v:
                    found[pair] = n
                    break
                seen[key] = s, v
    assert len(found) == 15
    print("First collision lengths (number of channel pairs):", sorted(Counter(found.values()).items()))

representatives = [
    ("012","021",0,3), ("01221","02112",0,4),
    ("011022","012021",0,1), ("011022","012021",1,2),
]

def relabelled():
    for x,y,a,b in representatives:
        x,y = tuple(map(int,x)), tuple(map(int,y))
        assert collision(x,y,a,b)
        for p in permutations(range(3)):
            yield tuple(p[i] for i in x), tuple(p[i] for i in y)

if __name__ == "__main__":
    search()
    pairs = list(relabelled())
    assert all(any(collision(x,y,a,b) for x,y in pairs) for a,b in combinations(range(6),2))
    for x,y,a,b in representatives:
        print(x,y,channels[a],channels[b])
