"""Check the published-size seven-view example by counting every occupied line."""
from collections import Counter
from itertools import combinations
from math import gcd


DIRECTIONS = [(1, 0), (0, 1), (1, 1), (1, -1), (2, 1), (1, 2), (2, -1)]
F = [(0, 0), (1, 3), (2, 0), (3, -2), (4, 3),
     (4, 5), (5, 1), (6, -1), (7, 4), (8, 2)]
G = [(0, 1), (1, -1), (2, 4), (3, 2), (4, -2),
     (4, 0), (5, 5), (6, 3), (7, 0), (8, 3)]


def main():
    if len(set(F)) != 10 or len(set(G)) != 10 or set(F) & set(G):
        raise ValueError("Expected disjoint ten-point sets")
    if len(DIRECTIONS) != 7 or any(gcd(a, b) != 1 for a, b in DIRECTIONS):
        raise ValueError("Expected seven primitive directions")
    if any(a*d == b*c for (a, b), (c, d) in combinations(DIRECTIONS, 2)):
        raise ValueError("Parallel directions")
    for a, b in DIRECTIONS:
        f_counts = Counter(a*y - b*x for x, y in F)
        g_counts = Counter(a*y - b*x for x, y in G)
        if f_counts != g_counts:
            raise ValueError((a, b, f_counts, g_counts))
        print((a, b), sorted(f_counts.items()))
    print("Seven identical line-count functions on two disjoint ten-point sets.")


if __name__ == "__main__":
    main()
