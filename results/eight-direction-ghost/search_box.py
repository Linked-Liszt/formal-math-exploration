"""Exact eight-direction box search using binary support polynomials.

Single core. Memory is dominated by Python itself (small for the reported sides).
Run with --side 14. All coordinates range from 0 to side - 1 inclusive.
"""
import argparse
from collections import Counter
from itertools import combinations
from math import gcd
from time import monotonic


def direction_sets(side):
    # With remaining L1 budget B, the next sorted vector costs at most B / k.
    directions = sorted(
        ((a, b) for a in range(side) for b in range(1-side, side)
         if (a > 0 or b > 0) and gcd(a, b) == 1),
        key=lambda d: (abs(d[0]) + abs(d[1]), d))
    def extend(prefix, start, xleft, yleft):
        remaining = 8 - len(prefix)
        if remaining == 0:
            yield tuple(sorted(prefix))
            return
        for i in range(start, len(directions)):
            a, b = directions[i]
            if remaining * (a + abs(b)) > xleft + yleft:
                break
            if a <= xleft and abs(b) <= yleft:
                yield from extend(prefix + [(a, b)], i + 1, xleft-a, yleft-abs(b))
    yield from extend([], 0, side-1, side-1)


def orbit(dirs):
    images = set()
    for sign in (-1, 1):
        for swap in (False, True):
            image = []
            for a, b in dirs:
                b *= sign
                if swap:
                    a, b = b, a
                if a < 0 or (a == 0 and b < 0):
                    a, b = -a, -b
                image.append((a, b))
            images.add(tuple(sorted(image)))
    return images


def coloring(points, dirs):
    lines = []
    for a, b in dirs:
        groups = {}
        for i, (x, y) in enumerate(points):
            groups.setdefault(a*y-b*x, []).append(i)
        lines.extend(groups.values())
    # Test every balanced choice of positives after fixing colour at site zero.
    masks = [sum(1 << i for i in g) for g in lines]
    for others in combinations(range(1, len(points)), len(points)//2 - 1):
        positive = 1 + sum(1 << i for i in others)
        if all(2*(positive & line).bit_count() == line.bit_count() for line in masks):
            return [p for i, p in enumerate(points) if positive >> i & 1]
    return None


def run(side):
    start = monotonic()
    totals = Counter()
    for dirs in direction_sets(side):
        totals['admissible'] += 1
        if dirs != min(orbit(dirs)):
            continue
        totals['representatives'] += 1
        base = 1
        for a, b in dirs:
            # Multiply by the binomial with its exponent minima shifted to zero.
            base = (base << (a + side*max(b, 0))) ^ (base << (side*max(-b, 0)))
        width = side - sum(a for a, b in dirs)
        height = side - sum(abs(b) for a, b in dirs)
        shifts = [base << (x + side*y) for y in range(height) for x in range(width)]
        support = 0
        for j in range(1, 1 << len(shifts)):
            support ^= shifts[(j & -j).bit_length()-1]
            size = support.bit_count()
            if size in (18, 20, 22):
                totals[f'weight{size}'] += 1
                points = [(i % side, i // side) for i in range(side*side) if support >> i & 1]
                f = coloring(points, dirs)
                if f:
                    print('WITNESS', dirs, f, sorted(set(points)-set(f)), flush=True)
                    totals[f'witness{size}'] += 1
        totals['nonzero binary masks'] += (1 << len(shifts)) - 1
    print(f'side={side} {dict(totals)} elapsed={monotonic()-start:.3f}s')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--side', type=int, default=12)
    parser.add_argument("--directions-only", action="store_true")
    args = parser.parse_args()
    if args.directions_only:
        for dirs in direction_sets(args.side):
            if dirs == min(orbit(dirs)):
                print(*(v for pair in dirs for v in pair))
    else:
        run(args.side)
