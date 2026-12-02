"""Linear-subspace enumeration of exact mirror homometries of five occupied rows.

Only integer linear forms and exact Presburger feasibility checks are used.
Canonical row spaces and hit subspaces are small; one search thread.
"""

from itertools import permutations, product
from collections import Counter
from math import gcd
import json, sys

dim = 8
unit = [tuple(int(i == j) for i in range(dim)) for j in range(dim)]
m, a, c, b, n, p, q, r = unit
zero = (0,) * dim
lengths = (m, a, c, b, n)
dev = (zero, p, q, r, zero)


def sub(x, y):
    return tuple(i - j for i, j in zip(x, y))


def norm(v):
    if not any(v):
        return v
    k = gcd(*v)
    if next(i for i in v if i) < 0:
        k = -k
    return tuple(i // k for i in v)


def piv(v):
    return next(i for i, k in enumerate(v) if k)


def cancel(v, row, j):
    if v[j] == 0:
        return v
    return norm(tuple(u * row[j] - v[j] * w for u, w in zip(v, row)))


def insert(space, v):
    for row in space:
        v = cancel(v, row, piv(row))
    v = norm(v)
    if not any(v):
        return space
    j = piv(v)
    return tuple(sorted([cancel(row, v, j) for row in space] + [v], key=piv))


def rep(space, v):
    # Preserve the actual scale of the exponent; all reduced exponents use a
    # common denominator (the pivot coefficient product).
    v = list(v)
    for row in space:
        j = piv(row)
        v = [k * row[j] - v[j] * t for k, t in zip(v, row)]
    return tuple(v)


def lag(h):
    out = Counter()
    for i in range(5 - h):
        z = sub(dev[i + h], dev[i])
        for s, t, u in product((-1, 1), repeat=3):
            f = tuple(
                s * v + t * w + u * y for v, w, y in zip(z, lengths[i], lengths[i + h])
            )
            out[f] += s * t * u
    return [(f, v) for f, v in out.items() if v]


lags = [lag(2), lag(1)]
positive = [m, a, c, b, n, sub(n, m), p, r]


def possible(space):
    required = [rep(space, v) for v in positive]
    if zero in required:
        return False
    signs = set()
    for v in required:
        k = gcd(*v)
        v = tuple(j // k for j in v)
        if tuple(-j for j in v) in signs:
            return False
        signs.add(v)
    return True


def search():
    seen = set()
    complete = []

    def visit(space):
        if space in seen:
            return
        seen.add(space)
        if not possible(space):
            return
        for lag_terms in lags:
            sums = Counter()
            one = {}
            for f, v in lag_terms:
                k = rep(space, f)
                sums[k] += v
                one[k] = f
            minus = [one[k] for k, v in sums.items() if v < 0]
            if not minus:
                continue
            # Trying all opposite terms is exhaustive: in any solution the
            # positive coefficient at this exponent must cancel somewhere.
            k = max(sums, key=sums.get)
            target = one[k]
            for f in minus:
                visit(insert(space, sub(target, f)))
            return
        complete.append(space)

    for rhs in permutations((p, a, n)):
        space = ()
        for l, h in zip((r, m, b), rhs):
            space = insert(space, sub(l, h))
        visit(space)
    print("row spaces", len(seen), "terminal", len(complete), file=sys.stderr)
    return complete


def solve(space):
    import z3 as z

    v = [z.Int(k) for k in ("m", "a", "c", "b", "n", "p", "q", "r")]
    m, a, c, b, n, p, q, r = v
    s = z.Solver()
    s.set(timeout=3000)
    for row in space:
        s.add(sum(k * x for k, x in zip(row, v)) == 0)
    w = [m, a, c, b, n]
    d = [0, p, q, r, 0]
    s.add(m > 0, n > m, p > 0, r > 0, *[u > 0 for u in w])
    shear = z.Int("shear")
    s.add(shear >= 0, shear <= 1)
    for j in range(5):
        s.add((m - 1 + shear * j + d[j] - (w[j] - 1)) % 2 == 0)
    s.add((n - m) % 2 == 0)
    lo = [d[j] - w[j] + 1 for j in range(5)]
    hi = [d[j] + w[j] - 1 for j in range(5)]
    for i, k, j in (
        (i, k, j) for i in range(5) for k in range(i + 1, 5) for j in range(k + 1, 5)
    ):
        s.add((j - k) * lo[i] + (k - i) * lo[j] > (j - i) * (lo[k] - 2))
        s.add((j - k) * hi[i] + (k - i) * hi[j] < (j - i) * (hi[k] + 2))

    def ask():
        result = s.check()
        if result != z.sat:
            return str(result), None
        model = s.model()
        return "sat", [model.eval(var).as_long() for var in v + [shear]]

    base, example = ask()
    if base != "sat":
        return base, None, None
    for k in (3, 5, 7):
        s.add(sum(w) % k != 0)
    extra, ex = ask()
    return base, extra, ex or example


if __name__ == "__main__":
    kinds = Counter()
    for space in search():
        base, extra, ex = solve(space)
        kinds[base, extra] += 1
        if base != "unsat":
            print(json.dumps([space, base, extra, ex]), flush=True)
    print(kinds, file=sys.stderr)
