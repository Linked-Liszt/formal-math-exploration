"""Exact finite cross-check, standard library, under 100 MB. Runtime in NOTES.md."""
from itertools import product
from math import lcm
from time import perf_counter


def group_types(order, previous=1):
    """The divisibility chain of invariant factors, ignoring factors of one."""
    if order == 1:
        yield ()
    for m in range(2, order + 1):
        if order % m == 0 and m % previous == 0:
            for tail in group_types(order // m, m):
                yield (m,) + tail


def screen(moduli, length):
    group = list(product(*(range(m) for m in moduli)))
    number = {x: i for i, x in enumerate(group)}
    n = len(group)
    exponent = lcm(*moduli)
    neg = [number[tuple(-a % m for a, m in zip(x, moduli))] for x in group]
    add = [[number[tuple((a + b) % m for a, b, m in zip(x, y, moduli))]
            for y in group] for x in group]
    kernels = [sum(1 << j for j, y in enumerate(group)
                   if sum(a*b*(exponent//m) for a, b, m in zip(x, y, moduli))
                   % exponent == 0) for x in group]
    all_points = (1 << n) - 1
    suffix = [0] * (n + 1)
    for i in reversed(range(1, n)):
        suffix[i] = kernels[i] | suffix[i + 1]

    def extend(prefix, start, total, sums, covered):
        if covered | suffix[start] != all_points:
            return 0
        if len(prefix) == length - 1:
            last = neg[total]
            if last < start or covered | kernels[last] != all_points:
                return 0
            sequence = prefix + (last,)
            # Simultaneous negation is an automorphism. Count one per pair.
            return int(sequence <= tuple(sorted(neg[i] for i in sequence)))
        count = 0
        for i in range(start, n):
            if neg[i] in sums:
                continue
            translated = {add[i][j] for j in sums}
            count += extend(prefix + (i,), i, add[total][i], sums | translated,
                            covered | kernels[i])
        return count

    # A proper singleton would already sum to zero if a coordinate were zero.
    return extend((), 1, 0, {0}, 0)


# Width-two cases 1, 4, 5, 6 of Kurylenko's dimension-four table.
SPORADIC = {
    1: (2, [(1,1,0,0,0), (0,1,1,0,0), (0,0,1,1,0), (0,0,0,1,1)]),
    4: (4, [(0,1,1,1,1), (2,0,1,2,3)]),
    5: (4, [(0,0,1,1,2), (2,2,0,2,2), (0,2,3,3,0)]),
    6: (8, [(4,0,1,2,1), (4,4,0,4,4)]),
}


def split_controls():
    for case, (m, rows) in SPORADIC.items():
        words = {tuple(sum(a*b for a, b in zip(weights, col)) % m
                       for col in zip(*rows))
                 for weights in product(range(m), repeat=len(rows))}
        assert all(0 in x for x in words)
        assert all(sum(r) % m == 0 for r in rows)
        for mask in range(1, 31):
            assert any(sum(x for j, x in enumerate(r) if mask >> j & 1) % m
                       for r in rows)
        # A point private to kernel j witnesses why removing it fails.
        private = [sum(w[j] == 0 and w.count(0) == 1 for w in words) for j in range(5)]
        assert all(private)
        print(f"4D case {case}: {len(words)} codewords, private counts {private}")


def main():
    start = perf_counter()
    split_controls()
    # Positive control for the entire enumeration pipeline: twice the unit triangle.
    assert screen((2, 2), 3) == 1
    for order in range(1, 33):
        for moduli in sorted(group_types(order), key=lambda t: (len(t), t)):
            counts = [screen(moduli, length) for length in (6, 8)]
            print(f"order {order:2}, factors {moduli}: {counts}")
            assert counts == [0, 0]
    print(f"Elapsed {perf_counter() - start:.2f} s")


if __name__ == "__main__":
    main()
