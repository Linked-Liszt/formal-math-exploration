"""Exact incidence spectra and an independent evaluation of the character formula.

Run from the repo root with lean/capped.sh -m 8G python3 results/radon-spectrum/verify.py.
Python standard library only. About one minute and 200 MiB RSS for the supplied cases.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import prod
from time import monotonic


def incidence(q, blocks):
    """Stream ordered bases. Each basis is one edge between opposite decorated flags."""
    n = sum(blocks)
    field = VectorSpace(q, n)
    size = field.size
    zero = (0,)
    extend = field.extend

    def flag(basis, shape):
        space = zero
        key = []
        start = 0
        for width in shape:
            part = basis[start : start + width]
            key.extend(field.projection(space)[v] for v in part)
            start += width
            if start < n:
                for v in part:
                    space = extend(space, v)
        return tuple(key)

    ids, opp_ids = {}, {}
    rows, cols = [], []

    def enumerate_bases(basis, space):
        for v in range(1, size):
            if v in space:
                continue
            b = basis + (v,)
            if len(b) < n:
                enumerate_bases(b, extend(space, v))
                continue
            a = ids.setdefault(flag(b, blocks), len(ids))
            c = opp_ids.setdefault(flag(b[::-1], blocks[::-1]), len(opp_ids))
            if a == len(rows):
                rows.append([])
            if c == len(cols):
                cols.append([])
            rows[a].append(c)
            cols[c].append(a)

    enumerate_bases((), zero)
    degree = q ** cross(blocks)
    assert len(rows) == len(cols) == prod(size - q**i for i in range(n)) // degree
    assert all(len(r) == len(set(r)) == degree for side in (rows, cols) for r in side)
    field.extend.cache_clear()
    field.projection.cache_clear()
    return rows, cols


class VectorSpace:
    def __init__(self, q, n):
        self.q = q
        self.n = n
        self.size = q**n
        coords = list(product(range(q), repeat=n))
        assert q in (2, 3, 4) and self.size <= 256
        encode = {v: i for i, v in enumerate(coords)}
        if q == 4:  # Binary digits represent coefficients modulo t^2+t+1.

            def plus(x, y):
                return x ^ y

            def times(x, y):
                z = (x if y & 1 else 0) ^ (x << 1 if y & 2 else 0)
                return z ^ 7 if z & 4 else z
        else:

            def plus(x, y):
                return (x + y) % q

            def times(x, y):
                return (x * y) % q

        self.add = [
            bytes(encode[tuple(map(plus, a, b))] for b in coords) for a in coords
        ]
        self.mul = [
            bytes(encode[tuple(times(c, x) for x in v)] for v in coords)
            for c in range(q)
        ]
        self.units = [q ** (n - i - 1) for i in range(n)]

    @lru_cache(None)
    def extend(self, space, v):
        return tuple(sorted({self.add[u][m[v]] for u in space for m in self.mul}))

    def span(self, vectors):
        space = (0,)
        for v in vectors:
            space = self.extend(space, v)
        return space

    @lru_cache(None)
    def projection(self, space):
        out = bytearray(self.size)
        for v in range(self.size):
            out[v] = min(self.add[v][u] for u in space)
        return bytes(out)


def stabilizer_actions(field, blocks):
    """U times the diagonal torus, acting on framed flags by g -> t u g t^-1."""
    n, q = field.n, field.q
    group = []
    labels = [i for i, b in enumerate(blocks) for _ in range(b)]
    entries = [(i, j) for i in range(n) for j in range(n) if labels[i] < labels[j]]
    upper = []
    for values in product(range(q), repeat=len(entries)):
        columns = field.units.copy()
        for (i, j), value in zip(entries, values):
            columns[j] = field.add[columns[j]][field.mul[value][field.units[i]]]
        # Iterated Cartesian sums enumerate a linear map in coordinate order.
        images = [0]
        for col in columns:
            images = [field.add[v][m[col]] for v in images for m in field.mul]
        upper.append(bytes(images))
    for diag_tail in product(range(1, q), repeat=n - 1):
        diag = (1,) + diag_tail  # common scalar acts trivially
        images = [0]
        for c, unit in zip(diag, field.units):
            col = field.mul[c][unit]
            images = [field.add[v][m[col]] for v in images for m in field.mul]
        # bytes.translate requires a table of length 256 even on smaller fields.
        diag_map = bytes(images)
        maps = {}
        for c in set(diag):
            inv = next(i for i in range(1, q) if field.mul[i][c] == 1)
            maps[c] = bytes(field.mul[inv][v] for v in diag_map).ljust(256, b"\0")
        for perm in upper:
            scaled = {c: perm.translate(t) for c, t in maps.items()}
            group.append(tuple(scaled[c] for c in diag))
    assert all(p == bytes(range(field.size)) for p in group[0])
    return group


class Prefix:
    """Stabilizer of a canonical prefix of a decorated flag."""

    def __init__(self, subgroup, projection):
        self.subgroup = subgroup
        self.projection = projection
        self.moves = {}
        self.children = {}


class FlagOrbits:
    def __init__(self, field, blocks, group, order):
        self.field = field
        self.group = group
        self.order = order
        self.starts = [sum(blocks[:i]) for i, b in enumerate(blocks) for _ in range(b)]
        self.root = Prefix(range(len(group)), field.projection((0,)))

    def key(self, raw):
        basis = list(raw)
        node = self.root
        for i, position in enumerate(self.order):
            z = node.projection[basis[i]]
            if len(node.subgroup) == 1:
                # Only right-column reductions remain.
                for j in range(i, len(basis)):
                    span = self.field.span(basis[: self.starts[j]])
                    basis[j] = self.field.projection(span)[basis[j]]
                return tuple(basis)
            if z not in node.moves:
                w, h = min(
                    (node.projection[self.group[h][position][z]], h)
                    for h in node.subgroup
                )
                node.moves[z] = w, h
            w, h = node.moves[z]
            basis[i] = w
            if i + 1 == len(basis):
                break
            if h:
                perms = self.group[h]
                for j in range(i + 1, len(basis)):
                    basis[j] = perms[self.order[j]][basis[j]]
            if w not in node.children:
                fixed = [
                    h
                    for h in node.subgroup
                    if node.projection[self.group[h][position][w]] == w
                ]
                span = self.field.span(basis[: self.starts[i + 1]])
                node.children[w] = Prefix(fixed, self.field.projection(span))
            node = node.children[w]
        return tuple(basis)

    def opposite_flags(self, basis):
        lifts = []
        for i, v in enumerate(basis):
            space = self.field.span(basis[: self.starts[i]])
            lifts.append([self.field.add[v][s] for s in space])
        # Reverse column order, including a consistent relabeling within each block.
        yield from product(*reversed(lifts))


def compressed(q, blocks):
    n = sum(blocks)
    field = VectorSpace(q, n)
    group = stabilizer_actions(field, blocks)
    sides = [
        FlagOrbits(field, blocks, group, list(range(n))),
        FlagOrbits(field, blocks[::-1], group, list(reversed(range(n)))),
    ]
    base = sides[0].key(field.units)
    queues = [[base], []]
    ids = [{base: 0}, {}]
    rows = [[], []]
    while any(len(rows[i]) < len(queues[i]) for i in (0, 1)):
        for i in (0, 1):
            other = 1 - i
            for basis in queues[i][len(rows[i]) :]:
                neighbors = Counter()
                for b in sides[i].opposite_flags(basis):
                    key = sides[other].key(b)
                    j = ids[other].get(key)
                    if j is None:
                        j = len(queues[other])
                        queues[other].append(key)
                        ids[other][key] = j
                    neighbors[j] += 1
                rows[i].append(tuple(neighbors.items()))
    size = prod(q**n - q**i for i in range(n)) // q ** cross(blocks)
    field.extend.cache_clear()
    field.projection.cache_clear()
    return size, rows


def cross(blocks):
    return sum(a * b for i, a in enumerate(blocks) for b in blocks[i + 1 :])


def check(q, blocks, reduced=False):
    start = monotonic()
    if reduced:
        size, (rows, cols) = compressed(q, blocks)

        def apply(x):
            y = [sum(x[i] * mult for i, mult in col) for col in cols]
            return [sum(y[j] * mult for j, mult in row) for row in rows]
    else:
        rows, cols = incidence(q, blocks)
        size = len(rows)

        def apply(x):
            y = [sum(x[i] for i in col) for col in cols]
            return [sum(y[j] for j in row) for row in rows]

    # Newton basis trace equations for the multiplicities. Transitivity gives
    # trace f(R) = N times the first diagonal entry of f(R).
    roots = [q**i for i in range(1 + 2 * cross(blocks))]
    x = [1] + [0] * (len(rows) - 1)
    traces = []
    for r in roots:
        traces.append(size * x[0])
        x = [a - r * b for a, b in zip(apply(x), x)]
    assert not any(x), (q, blocks, "annihilator failed")
    counts = {}
    for i in reversed(range(len(roots))):

        def value(s):
            return prod(s - a for a in roots[:i])

        m = Fraction(
            traces[i] - sum(v * value(s) for s, v in counts.items()), value(roots[i])
        )
        assert m.denominator == 1 and m >= 0
        if m:
            counts[roots[i]] = int(m)
    assert sum(counts.values()) == size
    order = size * q ** cross(blocks)
    assert sum(s * m for s, m in counts.items()) == order
    if len(blocks) == 2:  # Independent second-moment check, Proposition 7.5.
        a, b = sorted(blocks)
        moment = 0
        for r in range(a + 1):
            maps = prod((q**a - q**i) * (q**b - q**i) for i in range(r))
            rank_r = maps // prod(q**r - q**i for i in range(r))
            moment += rank_r * q ** ((a - r) * (b - r))
        assert sum(s * s * m for s, m in counts.items()) == order * moment
    print(
        q,
        blocks,
        size,
        len(rows),
        dict(sorted(counts.items())),
        f"{monotonic() - start:.2f}s",
        flush=True,
    )
    return counts


@lru_cache(None)
def partitions(n, bound=None):
    if n == 0:
        return [()]
    limit = n if bound is None else min(n, bound)
    return [(a,) + tail for a in range(1, limit + 1) for tail in partitions(n - a, a)]


@lru_cache(None)
def schur(left, right):
    """Littlewood–Richardson rule, rows read from right to left, top first."""
    result = []
    for shape in partitions(sum(left) + sum(right)):
        if len(shape) < len(left) or any(x > y for x, y in zip(left, shape)):
            continue
        cells = [
            (i, j)
            for i, width in enumerate(shape)
            for j in reversed(range(left[i] if i < len(left) else 0, width))
        ]
        labels = {}
        used = [0] * len(right)

        def fill(pos):
            if pos == len(cells):
                return 1
            i, j = cells[pos]
            count = 0
            for k, limit in enumerate(right):
                if used[k] == limit or (k and used[k] == used[k - 1]):
                    continue
                if k <= labels.get((i - 1, j), -1) or k > labels.get(
                    (i, j + 1), len(right)
                ):
                    continue
                labels[i, j] = k
                used[k] += 1
                count += fill(pos + 1)
                used[k] -= 1
                del labels[i, j]
            return count

        coefficient = fill(0)
        if coefficient:
            result.append((shape, coefficient))
    return result


def irreducibles(q, n):
    # Nonzero Frobenius orbits of exact degree d in the multiplicative group.
    objects = [[()] if d == 0 else [] for d in range(n + 1)]
    orbit_counts = {}
    for d in range(1, n + 1):
        points = q**d - 1 - sum(e * c for e, c in orbit_counts.items() if d % e == 0)
        assert points % d == 0
        orbit_counts[d] = points // d
        for index in range(orbit_counts[d]):
            for total in reversed(range(d, n + 1)):
                for boxes in range(1, total // d + 1):
                    for p in partitions(boxes):
                        objects[total].extend(
                            x + (((d, index), p),) for x in objects[total - d * boxes]
                        )
    return objects


@lru_cache(None)
def character_product(left, right):
    a, b = dict(left), dict(right)
    colors = sorted(a.keys() | b.keys())
    options = [schur(a.get(c, ()), b.get(c, ())) for c in colors]
    return [
        (tuple(zip(colors, (p for p, m in terms))), prod(m for p, m in terms))
        for terms in product(*options)
    ]


@lru_cache(None)
def degree(q, label):
    n = sum(c[0] * sum(p) for c, p in label)
    numerator = prod(q**i - 1 for i in range(1, n + 1))
    denominator = 1
    for (d, _), p in label:
        for i, width in enumerate(p):
            for j in range(width):
                hook = width - j + sum(other > j for other in p[i + 1 :])
                numerator *= q ** (d * i)
                denominator *= q ** (d * hook) - 1
    assert numerator % denominator == 0
    return numerator // denominator


def content(label):
    return sum(
        d * (j - i)
        for (d, _), p in label
        for i, width in enumerate(p)
        for j in range(width)
    )


def predict(q, blocks):
    objects = irreducibles(q, max(blocks))
    counts = Counter()
    for labels in product(*(objects[k] for k in blocks)):
        constituents = {(): 1}
        for label in labels:
            new = Counter()
            for partial, weight in constituents.items():
                for outcome, lr in character_product(partial, label):
                    new[outcome] += weight * lr
            constituents = new
        offset = cross(blocks) - sum(map(content, labels))
        regular_weight = prod(degree(q, label) for label in labels)
        for outcome, lr in constituents.items():
            exponent = offset + content(outcome)
            assert 0 <= exponent <= 2 * cross(blocks)
            counts[q**exponent] += lr * regular_weight * degree(q, outcome)
    return counts


def compositions(n):
    if not n:
        yield ()
    for first in range(1, n + 1):
        for rest in compositions(n - first):
            yield (first,) + rest


if __name__ == "__main__":
    start = monotonic()
    assert check(2, (2, 2)) == {1: 256, 4: 272, 16: 588, 64: 143, 256: 1}
    for q, n in [
        (2, 2),
        (3, 2),
        (4, 2),
        (2, 3),
        (3, 3),
        (4, 3),
        (2, 4),
        (3, 4),
        (4, 4),
        (2, 5),
    ]:
        for shape in compositions(n):
            if len(shape) == 1:
                continue
            independent = check(q, shape, reduced=(n >= 4))
            assert independent == predict(q, shape), (q, shape)
    print(
        f"All incidence multiplicities match the content formula. Total {monotonic() - start:.2f}s"
    )
