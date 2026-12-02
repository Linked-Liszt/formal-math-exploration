"""Accumulate all 128 counts by partitioning embeddings at the fourth position."""
from itertools import combinations
from math import comb


def triples(word):
    counts = [0] * 8
    for a, b, c in combinations(word, 3):
        counts[4*a + 2*b + c] += 1
    return counts


def seven_deck(word):
    bits = list(map(int, word))
    counts = [0] * 128
    for i, middle in enumerate(bits):
        left, right = triples(bits[:i]), triples(bits[i+1:])
        for a, x in enumerate(left):
            for b, y in enumerate(right):
                counts[16*a + 8*middle + b] += x*y
    return tuple(counts)


if __name__ == "__main__":
    w = "100011001100010011010010001100110001011000100110"
    v = w[::-1]
    d = seven_deck(w)
    assert len(w) == 48 and w != v and d == seven_deck(v)
    assert sum(d) == comb(48, 7)
    assert d != seven_deck("0" + w[1:])
    print(v, sum(d), len(d))
