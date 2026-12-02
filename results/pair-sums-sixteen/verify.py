"""Exact structural regression checks, Python 3 standard library, a few seconds."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod


def deck(a):
    return tuple(sorted(x + y for x, y in combinations(a, 2)))


def recover_doubled(sums, n):
    """All real preimages, returned with entries doubled. Input is a sorted integral deck."""
    assert n >= 3 and len(sums) == n * (n - 1) // 2
    found = set()
    for s23 in set(sums[:n]):
        first = sums[0] + sums[1] - s23
        remaining = Counter(2 * s for s in sums)
        a = [first]
        while remaining and len(a) < n:
            new = min(remaining) - first
            need = Counter(old + new for old in a)
            if new < a[-1] or any(remaining[s] < k for s, k in need.items()):
                break
            remaining -= need
            a.append(new)
        if len(a) == n and not remaining:
            assert deck(a) == tuple(2 * s for s in sums)
            found.add(tuple(a))
    return found


def triality(r):
    # All three bags returned in the same scale (twice the coordinates).
    bags = [[sign * 2 * v for v in r for sign in (-1, 1)], [], []]
    for signs in product((-1, 1), repeat=4):
        bags[1 if prod(signs) == 1 else 2].append(sum(s * v for s, v in zip(signs, r)))
    return [tuple(sorted(a)) for a in bags]


def parity_bags(steps):
    bags = [[], []]
    for bits in product((0, 1), repeat=len(steps)):
        bags[sum(bits) % 2].append(sum(b * x for b, x in zip(bits, steps)))
    return {tuple(sorted(a)) for a in bags}


def check_fiber(bags):
    sums, = {deck(a) for a in bags}
    assert recover_doubled(sums, len(next(iter(bags)))) == {
        tuple(2 * x for x in a) for a in bags
    }


def cubic_residual(deck_moments, t):
    """Predict q12 from the four squared radii and subtract its observed value."""
    p = {4: Fraction(t)}
    for j in (2, 6, 8):
        mixed = sum(comb(j, i) * p[i] * p[j-i] for i in range(2, j, 2))
        p[j] = (2 * deck_moments[j] - mixed) / Fraction(16 - 2**j)
    powers = {i: p[2*i] / 2 for i in range(1, 5)}
    elementary = [1]
    for j in range(1, 5):
        elementary.append(sum((-1)**(i-1) * elementary[j-i] * powers[i]
                              for i in range(1, j+1)) / j)
    for j in (5, 6):
        powers[j] = sum((-1)**(i-1) * elementary[i] * powers[j-i] for i in range(1, 5))
        p[2*j] = 2 * powers[j]
    mixed = sum(comb(12, i) * p[i] * p[12-i] for i in range(2, 12, 2))
    return -2040 * p[12] + mixed / 2 - deck_moments[12]


def main():
    eight = Counter()
    for radii in combinations_with_replacement(range(7), 4):
        labels = triality(radii)
        bags = set(labels)
        check_fiber(bags)
        eight[len(bags)] += 1
        sums = deck(labels[0])
        moments = {j: sum(s**j for s in sums) for j in (2, 6, 8, 12)}
        roots = [sum(v**4 for v in a) for a in labels]
        for t in range(4):
            assert cubic_residual(moments, t) == -15 * prod(t-r for r in roots)
    print("Four radii in [0,6], fiber size -> number of parameter tuples:", dict(sorted(eight.items())))
    sixteen = 0
    for steps in combinations_with_replacement(range(1, 7), 5):
        bags = parity_bags(steps)
        assert len(bags) == 2
        check_fiber(bags)
        sixteen += 1
    print("Five steps in [1,6], exact two-member fibers:", sixteen)
    a, b = sorted(parity_bags([1] * 5))
    assert len(deck(a)) == 120 and deck(a) == deck(b)
    assert deck(a) != deck((*b[:-1], b[-1] + 1))
    print("Sharpness pair:", a, b)
    print("120 sums, value -> multiplicity:", dict(sorted(Counter(deck(a)).items())))


if __name__ == "__main__":
    main()
