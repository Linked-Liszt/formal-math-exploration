#!/usr/bin/env python3
"""Exact checks for results/five-floodlights.  Python standard library only.

Run from anywhere:  python3 verify.py          (about 1-2 minutes)
                    python3 verify.py --quick  (smaller random samples)

Conventions.  A pentagon is a list of five rational points in counterclockwise order.
cross(a, b) = a.x*b.y - a.y*b.x.  A floodlight (wedge) at apex V is given by two direction
vectors u, w with cross(u, w) >= 0; it is the closed cone {x : cross(u, x-V) >= 0, cross(x-V, w) >= 0}.
Its aperture is the angle between u and w.  "Aperture <= pi/5" is tested exactly with
cos(pi/5)^2 = (3+sqrt5)/8; "angle > pi/6" exactly with cos(pi/6)^2 = 3/4.

Checks
 1. Pentagram identity: the five tip angles of a convex pentagon sum to pi (exact test: the product
    of the five complex numbers conj(V_{i+2}-V_i)*(V_{i+3}-V_i) is a negative real), and the
    five vertex-to-opposite-edge triangles cover the pentagon (exact), on random rational pentagons.
 2. Sliding-pentagram covering theorem (proved in PROOF.md and in Check.lean): random rational
    pentagons with random sliders, at least one behind and one ahead, are covered (exact).
    A configuration with every slider ahead that leaves a hole is exhibited: the hypothesis matters.
 3. Illumination certificates, five floodlights of aperture <= pi/5, one per vertex (exact):
    (a) direct aimings for the nine hardest pentagons found by the numerical search;
    (b) sliding-pentagram certificates, found by a small numerical search and then verified
        exactly, for random rational pentagons.
 4. Lower bound: the integer pentagon P* = (16,-6),(9,5),(-2,1),(-1,-8),(5,-13) cannot be
    illuminated by five vertex floodlights of aperture pi/6: 84 rational witness points, exact
    pairwise angle tests, exhaustive search over one angular window per vertex.
"""
import math
import random
import sys
import time
from fractions import Fraction as F

QUICK = "--quick" in sys.argv
T0 = time.time()


# ----------------------------------------------------------------------------- basic geometry
def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def comb(a, b, s):
    """(1-s) a + s b"""
    return (a[0] + s * (b[0] - a[0]), a[1] + s * (b[1] - a[1]))


def angle_le_pi5(u, w):
    """exact: angle(u, w) <= pi/5"""
    d = dot(u, w)
    if d <= 0:
        return False
    A = dot(u, u) * dot(w, w)
    L = 8 * d * d - 3 * A
    return L >= 0 and L * L >= 5 * A * A


def angle_gt_pi6(u, w):
    """exact: angle(u, w) > pi/6"""
    d = dot(u, w)
    return d <= 0 or 4 * d * d < 3 * dot(u, u) * dot(w, w)


def strictly_convex_ccw(P):
    n = len(P)
    return all(cross(sub(P[j], P[i]), sub(P[k], P[i])) > 0
               for i in range(n) for j in range(n) for k in range(n)
               if 0 < (j - i) % n < (k - i) % n)


def clip(poly, o, d, sgn):
    """part of convex polygon `poly` with sgn*cross(d, x-o) >= 0"""
    out = []
    n = len(poly)
    for k in range(n):
        A, B = poly[k], poly[(k + 1) % n]
        fa = sgn * cross(d, sub(A, o))
        fb = sgn * cross(d, sub(B, o))
        if fa >= 0:
            out.append(A)
        if (fa > 0 > fb) or (fa < 0 < fb):
            t = fa / (fa - fb)
            out.append((A[0] + t * (B[0] - A[0]), A[1] + t * (B[1] - A[1])))
    return out


def area2(poly):
    return sum(cross(poly[k], poly[(k + 1) % len(poly)]) for k in range(len(poly)))


def uncovered_pieces(P, wedges):
    """P minus the union of the closed wedges, as closures of pieces with nonempty interior.
    Outside wedge (V,u,w) = {cross(u,x-V) < 0} union {cross(x-V,w) < 0}; an intersection of P with
    open half-planes is nonempty iff its closure has positive area (P has nonempty interior)."""
    pieces = []

    def rec(i, poly):
        if len(poly) < 3 or area2(poly) == 0:
            return
        if i == len(wedges):
            pieces.append(poly)
            return
        V, u, w = wedges[i]
        rec(i + 1, clip(poly, V, u, -1))
        rec(i + 1, clip(poly, V, w, +1))

    rec(0, list(P))
    return pieces


def covers(P, wedges):
    return not uncovered_pieces(P, wedges)


def rat(x, den=10 ** 6):
    return F(round(x * den), den)


def rand_pentagon(rnd, den=1000):
    while True:
        P = []
        for i in range(5):
            r = rnd.uniform(0.15, 1.0)
            th = 2 * math.pi * (i + rnd.uniform(-0.47, 0.47)) / 5
            P.append((F(round(r * math.cos(th) * den), den), F(round(r * math.sin(th) * den), den)))
        if strictly_convex_ccw(P):
            return P


def interior_angles_deg(P):
    out = []
    for i in range(5):
        a = sub(P[(i + 1) % 5], P[i])
        b = sub(P[(i - 1) % 5], P[i])
        out.append(math.degrees(math.atan2(float(cross(a, b)), float(dot(a, b)))))
    return out


# ----------------------------------------------------------------------------- check 1
def check_pentagram(nsamp):
    rnd = random.Random(20261129)
    for _ in range(nsamp):
        P = rand_pentagon(rnd)
        # product of z_i = conj(a_i) * b_i, a_i = V_{i+2}-V_i, b_i = V_{i+3}-V_i; arg z_i = tip angle
        re, im = F(1), F(0)
        for i in range(5):
            a = sub(P[(i + 2) % 5], P[i])
            b = sub(P[(i + 3) % 5], P[i])
            zr, zi = dot(a, b), cross(a, b)          # conj(a)*b
            assert zi > 0                              # each tip angle in (0, pi)
            re, im = re * zr - im * zi, re * zi + im * zr
        assert im == 0 and re < 0                      # sum of tip angles = pi (mod 2 pi)
        s = sum(math.atan2(float(cross(sub(P[(i + 2) % 5], P[i]), sub(P[(i + 3) % 5], P[i]))),
                           float(dot(sub(P[(i + 2) % 5], P[i]), sub(P[(i + 3) % 5], P[i]))))
                for i in range(5))
        assert abs(s - math.pi) < 1e-9                 # and the sum is pi, not 3 pi
        W = [(P[i], sub(P[(i + 2) % 5], P[i]), sub(P[(i + 3) % 5], P[i])) for i in range(5)]
        assert covers(P, W)
    print(f"[1] pentagram identity and opposite-triangle cover: {nsamp} random rational pentagons OK")


# ----------------------------------------------------------------------------- sliders
def slider_point(P, j, s):
    """s in [-1,1]: s<=0 behind (on edge V_j V_{j-1}), s>=0 ahead (on edge V_j V_{j+1})"""
    if s >= 0:
        return comb(P[j], P[(j + 1) % 5], s)
    return comb(P[j], P[(j - 1) % 5], -s)


def slider_wedges(P, svec):
    p = [slider_point(P, j, svec[j]) for j in range(5)]
    return [(P[i], sub(p[(i + 2) % 5], P[i]), sub(p[(i + 3) % 5], P[i])) for i in range(5)]


def check_sliding_theorem(nsamp):
    rnd = random.Random(7)
    for _ in range(nsamp):
        P = rand_pentagon(rnd)
        while True:
            svec = [F(rnd.randint(-1000, 1000), 1000) for _ in range(5)]
            if min(svec) <= 0 <= max(svec):
                break
        assert covers(P, slider_wedges(P, svec))
    # the mixed hypothesis is needed: every slider far ahead can leave a hole
    rnd2 = random.Random(11)
    found = None
    for _ in range(2000):
        P = rand_pentagon(rnd2)
        svec = [F(rnd2.randint(600, 950), 1000) for _ in range(5)]
        pieces = uncovered_pieces(P, slider_wedges(P, svec))
        if pieces:
            found = (P, svec, pieces[0])
            break
    assert found is not None
    print(f"[2] sliding-pentagram theorem: {nsamp} random mixed configurations covered (exact); "
          f"an all-ahead configuration with an uncovered region found (hole area/2 = "
          f"{float(area2(found[2])) / 4:.3g})")


# ----------------------------------------------------------------------------- check 3a
HARD = {   # coordinates and B&B start angles (degrees, from edge V_i V_{i+1}, ccw) at aperture a0
    "opt2s0": ("0.499009 0.089264 -0.017893 0.612466 -0.506628 0.501746 -0.745963 -0.203997 0.015107 -0.642039",
               32.06, [48.4697, 62.0771, 62.8858, 56.2062, 47.0932]),
    "opt2s1": ("0.518736 -0.201969 0.247561 0.322676 -0.239672 0.203629 -0.346741 -0.110348 -0.024284 -0.533932",
               32.05, [46.8146, 48.2166, 63.2891, 65.2993, 53.3266]),
    "opt2s2": ("0.781793 -0.322445 0.467830 0.262980 -0.112190 0.061386 -0.053778 -0.418009 0.235405 -0.648605",
               32.11, [49.4691, 48.1052, 47.2283, 72.0583, 60.5612]),
    "opt3s0": ("0.872222 0.106222 0.213908 0.669018 -0.539997 0.628513 -0.854205 -0.519936 0.308072 -0.883816",
               32.09, [47.2736, 71.0090, 59.9359, 48.2754, 50.1083]),
    "opt3s1": ("0.997592 0.069359 0.128494 0.864326 -0.690357 0.326385 -0.688211 -0.358673 0.252482 -0.901396",
               32.03, [47.1859, 49.9099, 63.1937, 62.3123, 54.0487]),
    "opt3s2": ("0.931346 -0.261029 0.471164 0.882046 -0.653188 0.472865 -0.703353 -0.211229 -0.045969 -0.882653",
               32.06, [52.6896, 43.1097, 56.8090, 67.5296, 57.4056]),
    "opt3x": ("0.944112 -0.329625 0.456152 0.805130 -0.555820 0.516241 -0.749290 -0.120790 -0.095154 -0.870956",
              32.07, [47.6042, 45.6351, 62.7551, 63.2585, 58.4839]),
    "opt4s0": ("0.808010 -0.046004 0.188913 0.981994 -0.892853 0.371421 -0.518194 -0.715445 0.414124 -0.591966",
               32.5, [61.0362, 49.8814, 48.9015, 47.4209, 70.1278]),
    "Pstar": ("16 -6 9 5 -2 1 -1 -8 5 -13", 31.88, [47.5648, 49.5086, 48.4110, 71.8148, 58.9798]),
}


def parse_pentagon(s):
    v = [F(t) for t in s.split()]
    return [(v[2 * i], v[2 * i + 1]) for i in range(5)]


def aimed_wedges(P, starts_deg, a0_deg, total_deg=35.98):
    pad = (total_deg - a0_deg) / 2
    W = []
    for i, st in enumerate(starts_deg):
        e = sub(P[(i + 1) % 5], P[i])
        base = math.atan2(float(e[1]), float(e[0]))
        t0 = base + math.radians(st - pad)
        t1 = base + math.radians(st + a0_deg + pad)
        u = (rat(math.cos(t0), 10 ** 9), rat(math.sin(t0), 10 ** 9))
        w = (rat(math.cos(t1), 10 ** 9), rat(math.sin(t1), 10 ** 9))
        assert cross(u, w) > 0 and angle_le_pi5(u, w)
        W.append((P[i], u, w))
    return W


def check_hard():
    for name, (coords, a0, starts) in HARD.items():
        P = parse_pentagon(coords)
        assert strictly_convex_ccw(P)
        assert covers(P, aimed_wedges(P, starts, a0)), name
    print(f"[3a] the {len(HARD)} hardest pentagons from the numerical search are illuminated by five "
          f"floodlights of aperture <= pi/5 (exact)")


# ----------------------------------------------------------------------------- check 3b
def float_apertures(Pf, s):
    p = []
    for j in range(5):
        V = Pf[j]
        W = Pf[(j + 1) % 5] if s[j] >= 0 else Pf[(j - 1) % 5]
        f = abs(s[j])
        p.append((V[0] + f * (W[0] - V[0]), V[1] + f * (W[1] - V[1])))
    out = []
    for i in range(5):
        a = (p[(i + 2) % 5][0] - Pf[i][0], p[(i + 2) % 5][1] - Pf[i][1])
        b = (p[(i + 3) % 5][0] - Pf[i][0], p[(i + 3) % 5][1] - Pf[i][1])
        out.append(math.atan2(a[0] * b[1] - a[1] * b[0], a[0] * b[0] + a[1] * b[1]))
    return out


def slider_objective(Pf, s):
    if any(abs(t) > 1 for t in s) or not (min(s) <= 0 <= max(s)):
        return 1e9
    for j in range(5):   # consecutive sliders sharing an edge must not cross
        if s[j] > 0 and s[(j + 1) % 5] < 0 and s[j] - s[(j + 1) % 5] >= 1:
            return 1e9
    ap = float_apertures(Pf, s)
    if min(ap) < 0:
        return 1e9
    return max(ap)


def find_sliders(P, rnd):
    Pf = [(float(x), float(y)) for x, y in P]
    best, bs = 1e9, None
    for r in range(12):
        s = [0.0] * 5 if r == 0 else [rnd.uniform(-0.6, 0.6) for _ in range(5)]
        v = slider_objective(Pf, s)
        step = 0.25
        for it in range(700):
            t = [s[j] + (step * rnd.uniform(-1, 1) if rnd.random() < 0.5 else 0) for j in range(5)]
            if rnd.random() < 0.1:   # keep the mixed condition easy to satisfy
                t[rnd.randrange(5)] = 0.0
            w = slider_objective(Pf, t)
            if w <= v:
                v, s = w, t
            if it % 70 == 69:
                step *= 0.6
        if v < best:
            best, bs = v, s
        if best < math.radians(35.5):
            break
    return best, bs


def check_random_sliders(nsamp):
    rnd = random.Random(424242)
    rnd_opt = random.Random(99)
    n_trivial = n_ok = 0
    worst = 0.0
    fails = []
    for _ in range(nsamp):
        P = rand_pentagon(rnd)
        if min(interior_angles_deg(P)) <= 36.0:
            # one floodlight of aperture <= pi/5 at that vertex already covers P; check exactly
            i = min(range(5), key=lambda k: interior_angles_deg(P)[k])
            u, w = sub(P[(i + 1) % 5], P[i]), sub(P[(i - 1) % 5], P[i])
            assert angle_le_pi5(u, w) and covers(P, [(P[i], u, w)])
            n_trivial += 1
            continue
        val, s = find_sliders(P, rnd_opt)
        svec = [F(round(t * 10 ** 6), 10 ** 6) for t in s]
        if min(svec) > 0 or max(svec) < 0:
            fails.append(P)
            continue
        W = slider_wedges(P, svec)
        ok = all(cross(u, w) >= 0 and angle_le_pi5(u, w) for _, u, w in W) and covers(P, W)
        if ok:
            n_ok += 1
            worst = max(worst, math.degrees(val))
        else:
            fails.append(P)
    print(f"[3b] random rational pentagons: {nsamp} sampled, {n_trivial} have an angle <= 36 deg "
          f"(one light suffices, checked), {n_ok} certified by sliding pentagrams with all apertures "
          f"<= pi/5 (largest aperture used {worst:.2f} deg), {len(fails)} not certified by the "
          f"slider search")
    return fails


# ----------------------------------------------------------------------------- check 4
PSTAR = [(F(16), F(-6)), (F(9), F(5)), (F(-2), F(1)), (F(-1), F(-8)), (F(5), F(-13))]
WITNESS = """7777/1000 -2239/200; 321/25 -521/500; 8709/1000 602/125; 14427/1000 -6929/1000;
1671/200 871/250; 7397/1000 -3911/500; 4991/1000 -507/40; 709/50 -3177/1000; 1338/125 -9133/1000;
10321/1000 -2259/1000; -271/250 -1649/250; 661/200 -5013/1000; 1429/500 1323/500; 5131/1000 3501/1000;
5219/1000 -12787/1000; 2279/1000 -1322/125; 271/100 -347/200; 9517/1000 -9993/1000; 469/1000 -1417/250;
-1451/1000 -2621/1000; 3489/1000 -3469/1000; 2301/250 -403/200; 2119/200 -142/125; 959/250 -11907/1000;
2427/200 -193/500; 1021/250 2981/1000; 633/40 -2961/500; 2621/1000 -4473/1000; 1939/500 -1453/250;
1041/1000 -9509/1000; 104/25 -1243/500; 651/250 -6107/1000; 803/125 -3039/500; 2713/500 -1193/500;
1692/125 -1143/500; 521/100 -6103/1000; 6069/1000 -1523/125; 5569/500 -1767/200; 389/100 -1086/125;
3367/500 -673/1000; 15101/1000 -4821/1000; -499/500 -38/5; 4531/1000 -57/125; -747/1000 -2013/250;
7771/1000 -7003/1000; 407/125 -213/1000; -21/500 1623/1000; 5931/500 323/1000; 1411/200 -9093/1000;
1698/125 -7329/1000; 3389/1000 1359/500; 4571/500 -23/4; 5719/500 431/1000; 6353/1000 3977/1000;
2641/500 -516/125; 594/125 1653/500; 12309/1000 -237/250; 583/50 -4283/500; 1401/1000 -1627/500;
1326/125 -311/500; 1263/1000 -2741/1000; 1021/500 -2937/1000; 2179/250 -9; 291/100 -3719/1000;
-961/500 173/200; 52/5 -4733/500; 2467/250 -1609/500; 5981/1000 -1263/1000; -224/125 423/500;
8543/1000 -1521/250; 443/50 -3327/1000; -1333/1000 -367/200; 2961/1000 -11157/1000; 2677/1000 -2677/250;
-339/250 -2251/500; 198/25 -217/100; 327/40 -209/200; -1187/1000 -2927/500; 241/100 302/125;
5411/500 493/250; 1023/100 -5743/1000; 6591/1000 -11889/1000; 511/250 137/1000; 7243/1000 -149/20"""


def parse_witness():
    X = []
    for item in WITNESS.replace("\n", " ").split(";"):
        a, b = item.split()
        X.append((F(a), F(b)))
    return X


def windows(P, X, i, incompatible=None):
    """Maximal sets of witness points that one aperture-pi/6 wedge at V_i can contain.
    Soundness: two points in one closed wedge of aperture pi/6 at V subtend an angle <= pi/6 at V
    (Check.lean, dot_ge_of_mem).  All witnesses lie in the interior angle at V_i (< pi), so they are
    totally ordered by direction; a set of pairwise compatible points is contained in the run that
    starts at its first point and extends while the angle to that first point is <= pi/6."""
    V = P[i]
    incompatible = incompatible or angle_gt_pi6
    import functools

    def cmp(a, b):
        c = cross(sub(X[a], V), sub(X[b], V))
        return -1 if c > 0 else (1 if c < 0 else 0)

    order = sorted(range(len(X)), key=functools.cmp_to_key(cmp))
    wins = []
    for s in range(len(order)):
        mask, t = 0, s
        while t < len(order) and not incompatible(sub(X[order[s]], V), sub(X[order[t]], V)):
            mask |= 1 << order[t]
            t += 1
        wins.append(mask)
    maximal = []
    for w in sorted(set(wins), key=lambda z: -bin(z).count("1")):
        if not any(w | z == z for z in maximal):
            maximal.append(w)
    return maximal


def coverable(P, X, incompatible=None):
    """exhaustive search: one window per vertex covering all of X?  Returns (bool, nodes)."""
    W = [windows(P, X, i, incompatible) for i in range(5)]
    full = (1 << len(X)) - 1
    nodes = [0]

    def dfs(cov, used):
        nodes[0] += 1
        rem = full & ~cov
        if rem == 0:
            return True
        best = None
        r = rem
        while r:   # branch on the uncovered point with the fewest options
            b = r & -r
            r ^= b
            opts = [(i, w) for i in range(5) if not used >> i & 1 for w in W[i] if w & b]
            if best is None or len(opts) < len(best):
                best = opts
            if len(best) <= 1:
                break
        return any(dfs(cov | w, used | 1 << i) for i, w in best)

    return dfs(0, 0), nodes[0]


def check_lower_bound():
    P, X = PSTAR, parse_witness()
    assert strictly_convex_ccw(P)
    assert len(set(X)) == len(X) == 84
    for x in X:   # strictly inside P*
        assert all(cross(sub(P[(i + 1) % 5], P[i]), sub(x, P[i])) > 0 for i in range(5))
    ok, nodes = coverable(P, X)
    assert not ok
    # controls: the same search does find covers when they exist
    assert coverable(P, X, lambda u, w: not angle_le_pi5(u, w))[0]      # aperture pi/5: coverable
    assert coverable(P, X[:42])[0] and coverable(P, X[42:])[0]          # each half alone: coverable
    print(f"[4] P* = (16,-6),(9,5),(-2,1),(-1,-8),(5,-13) is NOT illuminable by five vertex floodlights "
          f"of aperture pi/6: 84 witness points, exhaustive search ({nodes} nodes) finds no cover; "
          f"controls (aperture pi/5, each half of the witness set) are coverable")


if __name__ == "__main__":
    check_pentagram(60 if QUICK else 300)
    check_sliding_theorem(60 if QUICK else 300)
    check_hard()
    fails = check_random_sliders(40 if QUICK else 300)
    check_lower_bound()
    print(f"all checks passed in {time.time() - T0:.1f} s" + (" (quick mode)" if QUICK else ""))
    if fails:
        print(f"note: {len(fails)} sampled pentagons were not certified by the quick slider search "
              f"(this is a heuristic search, not a counterexample).")
