"""Post-check for mirror6_opus.c (claude-opus-5-5, 2026-11-29).

Usage (from the repository root):
  gcc -O2 -o .scratch/planar-covariogram-opus/mirror6 results/planar-covariogram/mirror6_opus.c
  lean/capped.sh -m 2G .scratch/planar-covariogram-opus/mirror6 R > .scratch/planar-covariogram-opus/m6_R.txt
  lean/capped.sh -m 4G uv run --with sympy python results/planar-covariogram/mirror6_check_opus.py .scratch/planar-covariogram-opus/m6_R.txt

For every reported six-row set A with g_A = g_{phi(A)}: re-verify lattice-convexity of A and phi(A) and the
covariogram identity exactly, discard trivial cases (phi(A) a translate of A or -A), deduplicate, and test
constructibility exactly: is there a grouping of the irreducible factors of A's generating polynomial into
0/1 polynomials S, T with S*T = A and S*T^* or S^*T equal to phi(A) up to translation?
Memory: < 1 GB.  Runtime: seconds for R <= 12, a few minutes for R = 30.
"""
import re
import sys
from itertools import product
from pathlib import Path

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_opus import norm, neg, covariogram, lattice_convex  # noqa: E402

x, y = sp.symbols("x y")


def build(s, n, d):
    a, b = set(), set()
    for j in range(6):
        cj = n[0] - 1 + s * j
        left = (cj + d[j] - n[j] + 1) // 2
        for xx in range(left, left + n[j]):
            a.add((xx, j))
            b.add((cj - xx, j))
    return a, b


def poly(pts):
    dx = min(p[0] for p in pts)
    dy = min(p[1] for p in pts)
    return sp.Poly.from_dict({(i - dx, j - dy): 1 for i, j in pts}, (x, y), domain=sp.ZZ)


def support01(p):
    d = p.as_dict()
    return set(d) if set(d.values()) in ({1}, {-1}) else None


def constructible(a, b):
    f = poly(a)
    _, facs = f.factor_list()
    targets = (norm(b), norm(neg(b)))
    for exps in product(*[range(m + 1) for _, m in facs]):
        s = sp.Poly(1, x, y, domain=sp.ZZ)
        for (g, m), e in zip(facs, exps):
            s *= g ** e
        t = f.exquo(s)
        S, T = support01(s), support01(t)
        if S is None or T is None or len(S) * len(T) != len(a):
            continue
        flip = {(p[0] - q[0], p[1] - q[1]) for p in S for q in T}
        if len(flip) == len(a) and norm(flip) in targets:
            return S, T
    return None


def main(path):
    seen, triv, good, bad, sizes = set(), 0, 0, [], []
    for line in open(path):
        m = re.match(r"HIT N=(\d+) s=(\d+) n=([\d,]+) d=([-\d,]+)", line)
        if not m:
            continue
        s = int(m.group(2))
        n = list(map(int, m.group(3).split(",")))
        d = list(map(int, m.group(4).split(",")))
        a, b = build(s, n, d)
        assert lattice_convex(a) and lattice_convex(b) and covariogram(a) == covariogram(b)
        if norm(b) in (norm(a), norm(neg(a))):
            triv += 1
            continue
        key = frozenset([norm(a), norm(b), norm(neg(a)), norm(neg(b))])
        if key in seen:
            continue
        seen.add(key)
        sizes.append(len(a))
        if constructible(a, b) is None:
            bad.append((len(a), s, n, d))
            print("NOT CONSTRUCTIBLE", len(a), s, n, d, flush=True)
        else:
            good += 1
    print(f"trivial hits {triv}; nontrivial classes {len(seen)} (sizes {min(sizes, default=0)}..{max(sizes, default=0)}); "
          f"constructible {good}; not constructible {len(bad)}")


if __name__ == "__main__":
    main(sys.argv[1])
