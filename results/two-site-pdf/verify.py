"""Exact finite search using only the Python standard library (one core, <1 GB at defaults)."""
from collections import Counter, defaultdict
from itertools import product
from math import gcd, isqrt, lcm
import argparse


def forms(height):
    groups = defaultdict(list)
    for c in range(1, height + 1):
        for a in range(1, c + 1):
            for b in range(a + 1):
                if gcd(gcd(a, b), c) != 1:
                    continue
                disc = 4*a*c - b*b
                h = max(i for i in range(1, isqrt(disc) + 1) if disc % (i*i) == 0)
                groups[disc // (h*h)].append((a, b, c, h))
    return groups


def offsets(a, b, c, m):
    # Orbit pruning only by explicit integral isometries of the form.
    seen = set()
    for p, q in product(range(m), repeat=2):
        if (p, q) in seen or gcd(gcd(p, q), m) != 1:
            continue
        todo = [(p, q)]
        while todo:
            x, y = todo.pop()
            if (x, y) in seen:
                continue
            seen.add((x, y))
            images = [(-x, -y)]
            if not b:
                images.append((-x, y))
            if b == a:
                images.append((-x-y, y))
            if a == c:
                images.append((y, x))
            todo.extend((u % m, v % m) for u, v in images)
        yield p, q


def rows(form, m, p, q, cutoff):
    a, b, c, h = form
    limit = cutoff*h*m*m
    disc = 4*a*c - b*b
    ymax = isqrt(4*a*limit // disc)
    for y in range(-ymax + (q+ymax) % m, ymax+1, m):
        width = isqrt(4*a*limit - disc*y*y)
        # |2ax+by| <= width, x congruent to p modulo m
        lo = -((width+b*y) // (2*a))
        hi = (width-b*y) // (2*a)
        x = lo + (p-lo) % m
        if x <= hi:
            yield y, x, (hi-x)//m + 1


def moments(form, m, p, q, cutoff):
    a, b, c, h = form
    count = total = 0
    for y, x, n in rows(form, m, p, q, cutoff):
        pairs = n*(n-1)//2
        squares = pairs*(2*n-1)//3
        total += n*(a*x*x+b*x*y+c*y*y) + m*(2*a*x+b*y)*pairs + a*m*m*squares
        count += n
    return count, total


def spectrum(case, cutoff, unit):
    form, m, p, q = case
    a, b, c, h = form
    hist = Counter()
    for k, u, v in [(1, 0, 0), (m, p, q)]:
        scale = unit // (h*k*k)
        for y, start, n in rows(form, k, u, v, cutoff):
            for x in range(start, start+k*n, k):
                hist[scale*(a*x*x+b*x*y+c*y*y)] += 1
    return hist


def search(height, max_order):
    stats = Counter()
    for d, group in forms(height).items():
        cutoff = 128*(isqrt(d-1)+1)
        unit = lcm(*(f[3] for f in group))*lcm(*range(1, max_order+1))**2
        buckets = defaultdict(list)
        for form in group:
            a, b, c, h = form
            stats['forms'] += 1
            base_count, base_sum = moments(form, 1, 0, 0, cutoff)
            for m in range(3, max_order+1):
                for p, q in offsets(a, b, c, m):
                    count, total = moments(form, m, p, q, cutoff)
                    key = (base_count+count, base_sum*(unit//h) + total*(unit//(h*m*m)))
                    buckets[key].append((form, m, p, q))
                    stats['patterns'] += 1
        stats['square_classes'] += 1
        for bucket in buckets.values():
            if len(bucket) < 2:
                continue
            stats['moment_buckets_with_ties'] += 1
            stats['moment_pairs'] += len(bucket)*(len(bucket)-1)//2
            exact = defaultdict(list)
            for case in bucket:
                sig = tuple(sorted(spectrum(case, cutoff, unit).items()))
                for prev in exact[sig]:
                    print('FULL PREFIX MATCH', d, cutoff, prev, case, flush=True)
                    stats['full_pairs'] += 1
                exact[sig].append(case)
    print(f"Full shell matches: {stats['full_pairs']}", flush=True)
    print(dict(stats), flush=True)


def check_exceptional_shapes():
    # Squared lengths are in quarter units. Phase coordinates count quarter turns.
    def visible_shells(a, b, c, phase_x, phase_y):
        weights = Counter()
        disc = 4*a*c - b*b
        # Completing the square in each variable gives independent bounds.
        xmax = isqrt(4*c*13 // disc)
        ymax = isqrt(4*a*13 // disc)
        for x in range(-xmax, xmax+1):
            for y in range(-ymax, ymax+1):
                t = a*x*x + b*x*y + c*y*y
                weight = (2, 1, 0, 1)[(phase_x*x + phase_y*y) % 4]
                if 0 < t <= 13 and weight:
                    weights[t] += weight
        return weights

    primitive = visible_shells(4, 3, 3, 1, 2)
    doubled = visible_shells(1, 1, 10, 2, 1)
    assert primitive == {4: 4, 10: 4, 12: 4, 13: 4}
    assert doubled == {4: 4, 10: 4, 12: 4}
    print("Exceptional shapes: reciprocal shell 13/4 has weights 4 and 0.")


def check_row_sums():
    # Independent Cartesian boxes for the direct-space search, including a skew form.
    for form in [(1, 0, 1, 2), (3, 2, 5, 2), (2, 2, 2, 2)]:
        a, b, c, h = form
        for m in range(1, 7):
            for p, q in product(range(m), repeat=2):
                cutoff = 14
                limit = cutoff*h*m*m
                disc = 4*a*c-b*b
                xmax = isqrt(4*c*limit // disc)
                ymax = isqrt(4*a*limit // disc)
                hist = Counter()
                for x in range(-xmax, xmax+1):
                    for y in range(-ymax, ymax+1):
                        k = a*x*x+b*x*y+c*y*y
                        if k <= limit and (x % m, y % m) == (p, q):
                            hist[k] += 1
                assert moments(form, m, p, q, cutoff) == (
                    sum(hist.values()), sum(k*n for k, n in hist.items())
                )
    print("Direct row sums agree with independent box enumeration.")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--height', type=int, default=10)
    parser.add_argument('--max-order', type=int, default=12)
    args = parser.parse_args()
    check_row_sums()
    check_exceptional_shapes()
    search(args.height, args.max_order)
