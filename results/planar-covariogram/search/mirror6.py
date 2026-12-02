"""Symbolic mirror search on six rows; per-root node budget, disk logs.

All exponents are homogeneous integral forms. Each branch equates exponents
which must cancel. Exact convexity and congruences on terminal spaces use Z3.
"""

import sys, json
from collections import Counter
from itertools import product, permutations
from math import gcd
from mirror import sub, insert, rep
import z3 as z

N = 10
unit = [tuple(int(i == j) for i in range(N)) for j in range(N)]
m, a, c, e, b, n, p, q, r, s = unit
zero = (0,) * N
w = (m, a, c, e, b, n)
d = (zero, p, q, r, s, zero)
lag = {}
for h in (1, 2, 3):
    raw = Counter()
    for j in range(h, 6):
        df = sub(d[j], d[j - h])
        for v, u, t in product((-1, 1), repeat=3):
            raw[
                tuple(v * k + u * l + t * k2 for k, l, k2 in zip(df, w[j - h], w[j]))
            ] += v * u * t
    lag[h] = [(v, k) for v, k in raw.items() if k]


def solve(space, primary, equal):
    x = z.Ints("m a c e b n p q r s")
    W = x[:6]
    D = [0, *x[6:], 0]
    sh = z.Int("shear")
    base = z.Solver()
    base.set(timeout=2500)
    base.add(
        x[0] > 0,
        (x[5] == x[0] if equal else x[5] > x[0]),
        *[u > 0 for u in W],
        sh >= 0,
        sh <= 1,
        x[primary] > 0,
    )
    if equal:
        base.add(z.Or(W[1] != W[4], W[2] != W[3], D[1] != D[4], D[2] != D[3]))
    for f in space:
        base.add(sum(a * b for a, b in zip(x, f)) == 0)
    for j in range(6):
        base.add((W[0] + sh * j + D[j] - W[j]) % 2 == 0)
    lo = [u - v + 1 for u, v in zip(D, W)]
    hi = [u + v - 1 for u, v in zip(D, W)]
    for i in range(6):
        for k in range(i + 1, 6):
            for j in range(k + 1, 6):
                base.add((j - k) * lo[i] + (k - i) * lo[j] > (j - i) * (lo[k] - 2))
                base.add((j - k) * hi[i] + (k - i) * hi[j] < (j - i) * (hi[k] + 2))
    base.add(*[sum(W) % k != 0 for k in (2, 3, 5, 7)])
    verdict = base.check()
    if verdict == z.sat:
        model = base.model()
        return "sat", [model.eval(v).as_long() for v in x + [sh]]
    return str(verdict), None


def root(space, primary, budget, equal):
    needed = [*w, unit[primary]]
    if not equal:
        needed.append(sub(n, m))
    seen = set()
    tallies = Counter()

    def visit(sp):
        if sp in seen or len(seen) >= budget:
            return
        seen.add(sp)
        rays = set()
        for v in needed:
            v = rep(sp, v)
            g = gcd(*v)
            if not g:
                return
            v = tuple(t // g for t in v)
            if tuple(-t for t in v) in rays:
                return
            rays.add(v)
        for h in range(3, 0, -1) if primary == 6 else range(2, 0, -1):
            sums = Counter()
            one = {}
            for f, v in lag[h]:
                key = rep(sp, f)
                sums[key] += v
                one[key] = f
            minus = [one[k] for k, v in sums.items() if v < 0]
            if not minus:
                continue
            wanted = one[max(sums, key=sums.get)]
            for f in minus:
                visit(insert(sp, sub(wanted, f)))
            return
        verdict, model = solve(sp, primary, equal)
        tallies[verdict] += 1
        if verdict != "unsat":
            print(json.dumps([verdict, model, sp]), flush=True)

    visit(space)
    print(
        "root",
        primary,
        len(seen),
        "budget",
        budget,
        dict(tallies),
        flush=True,
        file=sys.stderr,
    )


if __name__ == "__main__":
    # args: per-root budget, optional ratio n:m (integer, 0 = all), primary
    budget, ratio, primary = map(int, sys.argv[1:])
    if primary == 6:
        lhs = (s, m, b)
        rhs = (p, a, n)
        sp = ()
    else:
        lhs = (r, m, e)
        rhs = (q, c, n)
        sp = insert(insert((), p), s)
    if ratio:
        sp = insert(sp, sub(n, tuple(t * abs(ratio) for t in m)))
    roots = set()
    for perm in permutations(rhs):
        space = sp
        for u, v in zip(lhs, perm):
            space = insert(space, sub(u, v))
        roots.add(space)
    for space in sorted(roots):
        root(space, primary, budget, ratio < 0)
