"""Re-check short collision lists independently. Uses SymPy only for larger factorizations."""

from itertools import groupby, combinations, product
from pathlib import Path
import sys

import sympy as sp
from verify import add, sub, norm, fill, profile, neg, explanation

x, y = sp.symbols("x y")


def factors(a, b):
    # Laurent monomials are absorbed by translations; clear both valuations.
    dx = min(p[0] for p in a)
    dy = min(p[1] for p in a)
    poly = sp.Poly.from_dict({(i - dx, j - dy): 1 for i, j in a}, (x, y), domain=sp.ZZ)
    unit, facs = poly.factor_list()
    assert abs(unit) == 1
    choices = [range(m + 1) for _, m in facs]
    for exps in product(*choices):
        p = sp.Poly(1, x, y, domain=sp.ZZ)
        for (f, m), e in zip(facs, exps):
            p *= f**e
        q = poly.exquo(p)
        if any(len(set(f.coeffs())) != 1 or abs(f.coeffs()[0]) != 1 for f in (p, q)):
            continue
        s, t = p.monoms(), q.monoms()
        if len(s) * len(t) == len(a) and norm(sub(i, j) for i in s for j in t) == norm(
            b
        ):
            assert norm(add(i, j) for i in s for j in t) == norm(a)
            return s, t
    return None


def collision_groups(path):
    with path.open() as f:
        for key, rows in groupby(f, lambda line: line.split()[0]):
            entries = []
            for row in rows:
                v = list(map(int, row.split()[1:]))
                h = list(zip(v[::2], v[1::2]))
                a = fill(h)
                entries.append((a, h))
            yield key, entries


def audit(path):
    for key, rows in collision_groups(path):
        # These assertions record that no accidental hash collisions occurred.
        assert all(profile(a) == profile(rows[0][0]) for a, _ in rows)
        if len(rows) == 1:
            continue
        assert len(rows) == 2, (key, len(rows))
        for (a, ha), (b, hb) in combinations(rows, 2):
            assert norm(b) not in (norm(a), norm(neg(a)))
            sol = factors(a, b)
            if sol is None:
                print("RECHECK", key, ha, hb, flush=True)
                continue
            if len(a) <= 21:
                assert explanation(a, b) is not None
            s, t = sol
            print(len(a), key, *sorted((len(s), len(t))), flush=True)


if __name__ == "__main__":
    for filename in sys.argv[1:]:
        audit(Path(filename))
