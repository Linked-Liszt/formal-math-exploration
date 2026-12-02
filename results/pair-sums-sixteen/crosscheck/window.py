"""Exact box enumeration and an adversarial input for the submitted decoder."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
from runpy import run_path


def census(n, width):
    fibers = defaultdict(list)
    for bag in combinations_with_replacement(range(width + 1), n):
        counts = Counter(bag)
        deck = [0] * (2 * width + 1)
        for i, a in counts.items():
            deck[2 * i] += comb(a, 2)
            for j, b in counts.items():
                if j > i:
                    deck[i + j] += a * b
        assert sum(deck) == comb(n, 2)
        fibers[tuple(deck)].append(bag)
    hist = Counter(map(len, fibers.values()))
    assert sum(k * v for k, v in hist.items()) == comb(n + width, width)
    if n == 16:
        assert max(hist) == 2
        for partners in fibers.values():
            if len(partners) == 2:
                a, b = partners
                assert all(n * (x + y) == 2 * sum(a) for x, y in zip(a, reversed(b)))
    else:
        assert max(hist) == 3
        print("Example triple", next(v for v in fibers.values() if len(v) == 3))
    print(n, width, sorted(hist.items()))


if __name__ == "__main__":
    census(16, 5)
    census(8, 10)
    recover = run_path(str(Path(__file__).resolve().parents[1] / "verify.py"))["recover_doubled"]
    # Preserve deck length and support, changing one 2 to a 4. An integral
    # deck forces half-integral entries by 2a=(a+b)+(a+c)-(b+c).
    bad = [2]*9 + [4]*51 + [6]*50 + [8]*10
    assert 2 * sum(bad) % 15 and recover(bad, 16) == set()
