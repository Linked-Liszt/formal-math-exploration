"""Standalone exact checks for the claude-opus-5-5 (xhigh) attempt on SCA-09.

Run from the repository root:  lean/capped.sh -m 2G python3 results/planar-covariogram/verify_opus.py
Standard library only.  Memory well under 100 MB.  Runtime about 1 s, including the optional
hexagon replay at N=40 (needs gcc; skip it with --no-replay).

Checks
  1. The 288-case table of the five-row (2+2) mirror case, recomputed with my own exact
     elimination: every case is infeasible once the convexity bounds |d_j| <= n_j are added;
     without them exactly six positive rays remain, all with nonzero lag-1 moment.
  2. Theorem 1 (six unbalanced directions) on every certified pair of pairs.jsonl and on the
     hexagon hits: each nontrivial pair has >= 6 unbalanced edge classes, the classes whose
     lengths are swapped in B form a zero-sum set with >= 3 members, and so does the rest.
  3. Theorem 4 (mirror lemma) on real data: in every lattice direction (|coords| <= 6) where the
     flipped factor of a ledger pair has height 2 with translation-equal extreme rows and the
     other factor has no empty row, the partner is the image of A under a lattice reflection
     (i, j) -> (kappa + s j - i, j) up to translation.
  4. The hexagon-class hits (hexagon-opus.tsv): both sets lattice-convex, equal covariograms,
     nontrivial, and the T1 factor is the unimodular triangle (published family, k = 1).
  5. (Optional) recompile hexsearch_opus.c and replay the search for N = 40.
"""

from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import gcd
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent

# ---------------------------------------------------------------- small geometry helpers


def sub(p, q):
    return (p[0] - q[0], p[1] - q[1])


def cross(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def hull(points):
    pts = sorted(set(points))
    if len(pts) <= 2:
        return pts
    lower, upper = [], []
    for p in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    for p in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]  # counterclockwise


def fill(vertices):
    xs = [v[0] for v in vertices]
    ys = [v[1] for v in vertices]
    edges = list(zip(vertices, vertices[1:] + vertices[:1]))
    return {
        (x, y)
        for x in range(min(xs), max(xs) + 1)
        for y in range(min(ys), max(ys) + 1)
        if all(cross(a, b, (x, y)) >= 0 for a, b in edges)
    }


def lattice_convex(points):
    return fill(hull(points)) == set(points)


def norm(points):
    pts = set(points)
    m = min(pts)
    return frozenset(sub(p, m) for p in pts)


def neg(points):
    return {(-x, -y) for x, y in points}


def covariogram(points):
    pts = list(points)
    return Counter(sub(p, q) for p in pts for q in pts)


def edge_vectors(vertices):
    """Counterclockwise edge vectors of a polygon given by ccw vertices."""
    return [sub(b, a) for a, b in zip(vertices, vertices[1:] + vertices[:1])]


def primitive(v):
    g = gcd(abs(v[0]), abs(v[1]))
    return (v[0] // g, v[1] // g), g


def unbalanced_classes(points):
    """Map unoriented primitive edge direction -> signed length difference (len(+e) - len(-e)),
    where +e is the representative with (x>0) or (x==0 and y>0)."""
    lengths = Counter()
    for v in edge_vectors(hull(points)):
        e, g = primitive(v)
        lengths[e] += g
    out = {}
    for e in list(lengths):
        rep = e if (e[0] > 0 or (e[0] == 0 and e[1] > 0)) else (-e[0], -e[1])
        if rep in out:
            continue
        d = lengths.get(rep, 0) - lengths.get((-rep[0], -rep[1]), 0)
        if d:
            out[rep] = d
    return out


# ---------------------------------------------------------------- check 1: the 288 cases

VARS = "m a c b n p q r".split()


def lin(**kw):
    return tuple(Fraction(kw.get(v, 0)) for v in VARS)


def addv(u, v, k=1):
    return tuple(x + k * y for x, y in zip(u, v))


def nullspace(rows):
    rows = [list(r) for r in rows]
    piv = []
    ncol = len(VARS)
    for j in range(ncol):
        i = len(piv)
        k = next((k for k in range(i, len(rows)) if rows[k][j] != 0), None)
        if k is None:
            continue
        rows[i], rows[k] = rows[k], rows[i]
        rows[i] = [x / rows[i][j] for x in rows[i]]
        for k in range(len(rows)):
            if k != i and rows[k][j] != 0:
                f = rows[k][j]
                rows[k] = [x - f * y for x, y in zip(rows[k], rows[i])]
        piv.append(j)
    basis = []
    for f in range(ncol):
        if f in piv:
            continue
        v = [Fraction(0)] * ncol
        v[f] = Fraction(1)
        for i, p in enumerate(piv):
            v[p] = -rows[i][f]
        basis.append(tuple(v))
    return basis


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def strictly_feasible(basis, forms):
    """Is there t with all forms > 0 on the span of basis?  Exact for dim <= 2."""
    g = [tuple(dot(f, b) for b in basis) for f in forms]
    if any(all(x == 0 for x in gi) for gi in g):
        return None
    if len(basis) == 1:
        signs = {1 if gi[0] > 0 else -1 for gi in g}
        return (1,) if signs == {1} else ((-1,) if signs == {-1} else None)
    assert len(basis) == 2
    rays = []
    for g1, g2 in g:
        rays += [(-g2, g1), (g2, -g1)]
    for r1 in rays:
        for r2 in rays:
            d = (r1[0] + r2[0], r1[1] + r2[1])
            if d != (0, 0) and all(a * d[0] + b * d[1] > 0 for a, b in g):
                return d
    return None


def check_288():
    m, a, c, b, n, p, q, r = (lin(**{v: 1}) for v in VARS)
    zero = lin()
    rays, cases, dims = [], 0, Counter()
    for sign in (1, -1):
        u = tuple(sign * x for x in q)
        v = tuple(sign * x for x in addv(r, p, -1))
        pos = [m, a, c, b, n, p, r, addv(n, m, -1), u, v]
        bounds = [addv(a, p, -1), addv(b, r, -1)]  # a - p >= 0, b - r >= 0
        left3, right3 = (r, m, b), (p, a, n)
        left2 = (tuple(2 * x for x in u), tuple(2 * x for x in c), addv(n, m, -1),
                 tuple(2 * x for x in addv(m, n)))
        right2 = (tuple(2 * x for x in v), tuple(2 * x for x in a), tuple(2 * x for x in b),
                  addv(m, n))
        for P3 in permutations(right3):
            for P2 in permutations(right2):
                cases += 1
                eqs = [addv(x, y, -1) for x, y in zip(left3, P3)]
                eqs += [addv(x, y, -1) for x, y in zip(left2, P2)]
                basis = nullspace(eqs)
                dims[len(basis)] += 1
                if not basis:
                    continue
                t = strictly_feasible(basis, pos)
                if t is None:
                    continue
                assert len(basis) == 1, "a positive 2-dim case would need a new argument"
                w = tuple(t[0] * x for x in basis[0])
                w = tuple(x / w[0] for x in w)  # scale m = 1
                vals = dict(zip(VARS, w))
                mom = (vals["p"] * vals["m"] * vals["a"] + (vals["q"] - vals["p"]) * vals["a"] * vals["c"]
                       + (vals["r"] - vals["q"]) * vals["c"] * vals["b"] - vals["r"] * vals["b"] * vals["n"])
                viol = [dot(f, w) for f in bounds]
                rays.append((tuple(int(x) for x in w), int(mom), viol))
    assert cases == 288
    assert len(rays) == 6
    assert all(mom != 0 for _, mom, _ in rays)
    assert all(min(viol) < 0 for _, _, viol in rays)  # each ray breaks p <= a or r <= b
    print(f"[1] 288 cases; nullspace dimensions {dict(dims)}; positive rays (m,a,c,b,n,p,q,r):")
    for w, mom, viol in sorted(set((w, mom, tuple(vv)) for w, mom, vv in rays)):
        print(f"      {w}  lag-1 moment {mom}  (a-p, b-r) = {tuple(int(x) for x in viol)}")
    print("    every case infeasible with the convexity bounds; every ray has nonzero moment")


# ---------------------------------------------------------------- check 2: Theorem 1


def swapped_split(a_pts, b_pts):
    """Return (D_A, X) where X is the set of classes whose two lengths are swapped in B,
    after choosing the orientation of B (B or -B) that makes X the smaller part."""
    da = unbalanced_classes(a_pts)
    best = None
    for bb in (b_pts, neg(b_pts)):
        db = unbalanced_classes(bb)
        assert set(db) == set(da) and all(abs(db[e]) == abs(da[e]) for e in da)
        x = {e for e in da if db[e] == -da[e]}
        if best is None or len(x) < len(best):
            best = x
    return da, best


def zero_sum(da, part):
    sx = sum(da[e] * e[0] for e in part)
    sy = sum(da[e] * e[1] for e in part)
    return sx == 0 and sy == 0


def check_theorem1(pairs):
    worst = 99
    for a_pts, b_pts in pairs:
        da, x = swapped_split(a_pts, b_pts)
        rest = set(da) - x
        assert 3 <= len(x) and 3 <= len(rest), (len(x), len(rest))
        assert zero_sum(da, x) and zero_sum(da, rest)
        worst = min(worst, len(da))
    print(f"[2] Theorem 1 holds on {len(pairs)} nontrivial pairs; fewest unbalanced classes: {worst}")


# ---------------------------------------------------------------- check 3: Theorem 4


def egcd(a, b):
    if b == 0:
        return (a, 1, 0) if a >= 0 else (-a, -1, 0)
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def frames(maxc=6):
    """Unimodular frames (w, u): new coordinates i = <w,p>, j = <u,p>, u primitive, det [w;u] = 1."""
    for ux in range(-maxc, maxc + 1):
        for uy in range(0, maxc + 1):
            if (ux, uy) == (0, 0) or gcd(abs(ux), abs(uy)) != 1 or (uy == 0 and ux < 0):
                continue
            g, x, y = egcd(uy, -ux)  # x*uy + y*(-ux) = 1  ->  w = (x, y)
            assert g == 1 and x * uy - y * ux == 1
            yield (x, y), (ux, uy)


def apply(frame, pts):
    (wx, wy), (ux, uy) = frame
    return {(wx * x + wy * y, ux * x + uy * y) for x, y in pts}


def rows(pts):
    out = {}
    for i, j in pts:
        out.setdefault(j, []).append(i)
    return {j: sorted(v) for j, v in out.items()}


def mirror_hypotheses(flipped, common):
    rf, rc = rows(flipped), rows(common)
    js = sorted(rf)
    if js[-1] - js[0] != 2:
        return False
    lo, hi = rf[js[0]], rf[js[-1]]
    if [x - lo[0] for x in lo] != [x - hi[0] for x in hi]:
        return False
    jc = sorted(rc)
    return jc == list(range(jc[0], jc[-1] + 1))


def is_row_mirror(a_pts, b_pts, smax=60):
    target = norm(b_pts)
    for s in range(-smax, smax + 1):
        img = {(s * j - i, j) for i, j in a_pts}
        if norm(img) == target:
            return True
    return False


def height2_unbalanced(flipped, common):
    rf, rc = rows(flipped), rows(common)
    js = sorted(rf)
    if js[-1] - js[0] != 2 or len(rf[js[0]]) == len(rf[js[-1]]):
        return False
    jc = sorted(rc)
    return jc == list(range(jc[0], jc[-1] + 1))


def check_theorem4(ledger):
    instances = 0
    control, control_mirror = 0, 0
    for rec in ledger:
        s_pts = {tuple(p) for p in rec["S"]}
        t_pts = {tuple(p) for p in rec["T"]}
        a_pts = {(p[0] + q[0], p[1] + q[1]) for p in s_pts for q in t_pts}
        b_pts = {(p[0] - q[0], p[1] - q[1]) for p in s_pts for q in t_pts}
        # A = S + T.  Flip T: partner S - T.  Flip S: partner (-S) + T = -(S - T).
        for flipped, common, partner in ((t_pts, s_pts, b_pts), (s_pts, t_pts, neg(b_pts))):
            for fr in frames():
                f2, c2 = apply(fr, flipped), apply(fr, common)
                if height2_unbalanced(f2, c2):
                    control += 1
                    control_mirror += is_row_mirror(apply(fr, a_pts), apply(fr, partner))
                if not mirror_hypotheses(f2, c2):
                    continue
                instances += 1
                assert is_row_mirror(apply(fr, a_pts), apply(fr, partner)), (rec["n"], fr)
    assert instances > 0
    print(f"[3] Theorem 4 (mirror lemma) confirmed on {instances} (pair, factor, direction) instances;"
          f" control (height 2, unequal extreme rows): {control_mirror} of {control} are row mirrors")


# ---------------------------------------------------------------- check 4: hexagon hits


def hex_sets(a1, b1, c1, f1, f2):
    t1 = [(0, 0), (a1, 0), (b1, c1)]
    t2 = [(0, 0), f1, (f1[0] + f2[0], f1[1] + f2[1])]
    a_pts = fill(hull([(p[0] + q[0], p[1] + q[1]) for p in t1 for q in t2]))
    b_pts = fill(hull([(q[0] - p[0], q[1] - p[1]) for p in t1 for q in t2]))
    return t1, t2, a_pts, b_pts


def tile_check(a_pts, tile):
    """Greedy exact test that a_pts = S (+) tile for some S (first uncovered point rule)."""
    rem = set(norm(a_pts))
    tile = norm(tile)
    origins = []
    while rem:
        p = min(rem)
        block = {(p[0] + q[0], p[1] + q[1]) for q in tile}
        if not block <= rem:
            return None
        rem -= block
        origins.append(p)
    return origins


def check_hexagon(path):
    if not path.is_file():
        print("[4] hexagon-opus.tsv absent; skipped")
        return []
    pairs = []
    sizes = Counter()
    for line in path.read_text().splitlines():
        if line.startswith("#") or not line.strip():
            continue
        n, a1, b1, c1, f1x, f1y, f2x, f2y = map(int, line.split())
        t1, t2, a_pts, b_pts = hex_sets(a1, b1, c1, (f1x, f1y), (f2x, f2y))
        assert len(a_pts) == len(b_pts) == n
        assert lattice_convex(a_pts) and lattice_convex(b_pts)
        assert len(hull(a_pts)) == 6
        assert covariogram(a_pts) == covariogram(b_pts)
        assert norm(b_pts) not in (norm(a_pts), norm(neg(a_pts)))
        assert (a1, b1, c1) == (1, 0, 1)  # unimodular T1: the published family with k = 1
        s_origins = tile_check(a_pts, t1)
        assert s_origins is not None and len(s_origins) * 3 == n
        s_set = set(s_origins)
        flip = {(p[0] - q[0], p[1] - q[1]) for p in s_set for q in norm(t1)}
        assert norm(flip) in (norm(b_pts), norm(neg(b_pts)))
        pairs.append((a_pts, b_pts))
        sizes[n] += 1
    print(f"[4] {len(pairs)} hexagon-class hits re-verified (sizes {dict(sorted(sizes.items()))}); "
          "all are S (+) unimodular triangle")
    return pairs


def replay_hexagon(n=40):
    src = HERE / "hexsearch_opus.c"
    cc = shutil.which("gcc") or shutil.which("cc")
    if not (src.is_file() and cc):
        print("[5] replay skipped (no compiler or source)")
        return
    scratch = HERE.parent.parent / ".scratch" / "planar-covariogram-opus"
    scratch.mkdir(parents=True, exist_ok=True)
    exe = scratch / "hexsearch_replay"
    subprocess.run([cc, "-O2", "-o", str(exe), str(src)], check=True)
    out = subprocess.run([str(exe), str(n)], check=True, capture_output=True, text=True).stdout
    hits = [l for l in out.splitlines() if l.startswith("HIT")]
    print(f"[5] replay N={n}: {len(hits)} hits; {out.splitlines()[-1]}")


def main():
    t0 = time.time()
    check_288()
    ledger = [json.loads(l) for l in (HERE / "pairs.jsonl").read_text().splitlines() if l.strip()]
    pairs = [(fill([tuple(p) for p in rec["A_hull"]]), fill([tuple(p) for p in rec["B_hull"]]))
             for rec in ledger]
    hexpairs = check_hexagon(HERE / "hexagon-opus.tsv")
    check_theorem1(pairs + hexpairs)
    check_theorem4(ledger)
    if "--no-replay" not in sys.argv:
        replay_hexagon(40)
    print(f"all checks passed in {time.time() - t0:.1f} s")


if __name__ == "__main__":
    main()
