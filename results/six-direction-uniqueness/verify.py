#!/usr/bin/env python3
"""Run W4-B (2026-11-29): exact checks on binary uniqueness for even simple cycles of lattice directions.
Standard library, integer arithmetic only.  Run from the repository root:
    lean/capped.sh -m 6G python3 results/six-direction-uniqueness/verify.py        (about 1-2 minutes; ends "ALL OK")

Conventions of Ascolese-Dulio-Pagani, DAM 356 (2024): directions (a,b), a >= 0 (a = 0 => b = 1), grid [0,M) x [0,N),
h = sum a, k = sum |b|, F_S = prod (x^a y^b - 1) (b >= 0) or (x^a - y^-b) (b < 0), E = [0,M-h) x [0,N-k).
Binary uniqueness on the grid  <=>  no nonzero integer P with exponents in E has ||P F_S||_inf <= 1
(Hajdu-Tijdeman: the kernel of the line-sum map is the span of the translates x^u F_S, u in E; checked here by an
exact rank computation for the named examples).
Parts:
 A. named examples: the 9 x 14 counterexample (unique, C fails); the same set on 9 x 15 (NOT unique although no
    two-term ghost (x^w +- 1)F_S fits: the ghost is (1 + y + y^2)F_S; P(1,1) = 3 is odd, contradicting the 2024
    Theorem 1); a second set where the smallest ghost is y^2 - x + xy (not two-term, not a dilation).
 B. corrected Lemma 1: W_S (two-term binary ghosts) equals the set predicted by the corrected criterion.
 C. seeded random comparison over even simple cycles, d = 4 and d = 6: condition C, condition C' (D replaced by W_S),
    and exact uniqueness.  Asserts C => unique (the "if" half) and unique => C' (always true), and reports the
    disagreements between C and uniqueness.  Also: whenever C fails, two translates block each other's double pixels
    (Proposition 4), and every cycle whose directions use at most two classes mod 2 has W_S = D (Theorem 3).
"""
from itertools import product
from math import gcd
import random, sys, time
sys.setrecursionlimit(10000)
T0 = time.time()
ok = True

def check(cond, msg):
    global ok
    print(("ok   " if cond else "FAIL ") + msg)
    ok = ok and cond

def norm(v):
    a, b = v
    return (-a, -b) if a < 0 or (a == 0 and b < 0) else (a, b)

def ghost(S):
    g = {(0, 0): 1}
    for a, b in S:
        f = {(a, b): 1, (0, 0): -1} if b >= 0 else {(a, 0): 1, (0, -b): -1}
        new = {}
        for (x, y), c in g.items():
            for (p, q), d in f.items():
                k = (x + p, y + q); new[k] = new.get(k, 0) + c * d
        g = {p: v for p, v in new.items() if v}
    return g

def mul(P, F):
    out = {}
    for (x, y), c in P.items():
        for (p, q), d in F.items():
            k = (x + p, y + q); out[k] = out.get(k, 0) + c * d
    return {p: v for p, v in out.items() if v}

def hk(S):
    return sum(a for a, b in S), sum(abs(b) for a, b in S)

def even_simple_cycle(S):
    """(I, J) if S is an even simple cycle: distinct primitive normalised directions whose only nonzero
    {-1,0,1}-relation is +-(1_I - 1_J), with full support (2024, Definition 1); else None."""
    d = len(S)
    if d % 2 or len(set(S)) != d: return None
    if any(gcd(a, b) != 1 or norm((a, b)) != (a, b) for a, b in S): return None
    rel = [c for c in product((-1, 0, 1), repeat=d) if any(c) and next(x for x in c if x) == 1
           and sum(ci * u[0] for ci, u in zip(c, S)) == 0 and sum(ci * u[1] for ci, u in zip(c, S)) == 0]
    if len(rel) != 1 or 0 in rel[0]: return None
    return [u for c, u in zip(rel[0], S) if c == 1], [u for c, u in zip(rel[0], S) if c == -1]

def setD(I, J):
    D = set()
    for mi in product((0, 1), repeat=len(I)):
        for mj in product((0, 1), repeat=len(J)):
            w = (sum(u[0] for m, u in zip(mi, I) if m) - sum(u[0] for m, u in zip(mj, J) if m),
                 sum(u[1] for m, u in zip(mi, I) if m) - sum(u[1] for m, u in zip(mj, J) if m))
            D.add(w); D.add((-w[0], -w[1]))
    D.discard((0, 0))
    return D

def fits(w, ex, ey):  # the two-term ghost with shift w fits in the grid  <=>  |w1| < M-h and |w2| < N-k
    return abs(w[0]) < ex and abs(w[1]) < ey

def condition(Wset, ex, ey):  # "every w has |w1| >= M-h or |w2| >= N-k"
    return not any(fits(w, ex, ey) for w in Wset)

def twoterm(F, cand):
    """W_S = {w in cand : (x^w + 1)F or (x^w - 1)F has all coefficients in {-1,0,1}} (computed from the polynomial)"""
    W = set()
    for w in cand:
        for sg in (1, -1):
            if all(abs(v) <= 1 for v in mul({w: 1, (0, 0): sg}, F).values()): W.add(w)
    return W

def lemma1_corrected(F, w):
    """corrected Lemma 1 (PROOF.md, Lemma 1'): for w != 0, ||(x^w + sg)F|| <= 1 iff F(lam_d + w) = F(lam_d - w) = -sg*eps
    and there is no pair of simple points z, z - w with F(z - w) = sg F(z) != 0 (eps = F(lam_d)/2)."""
    ld = next(p for p, v in F.items() if abs(v) == 2); eps = F[ld] // 2
    res = set()
    for sg in (1, -1):
        c1 = F.get((ld[0] + w[0], ld[1] + w[1]), 0) == -sg * eps and F.get((ld[0] - w[0], ld[1] - w[1]), 0) == -sg * eps
        c2 = not any(abs(v) == 1 and F.get((z[0] - w[0], z[1] - w[1]), 0) == sg * v
                     for z, v in F.items() if z != ld and (z[0] - w[0], z[1] - w[1]) != ld)
        if c1 and c2: res.add(sg)
    return res

def find_ghost(F, ex, ey, limit=None):
    """Exact decision whether a nonzero integer P with exponents in E = [0,ex) x [0,ey) has ||P F|| <= 1.
    Translates in lexicographic order; at lam + u (lam = lex-least point of F, F(lam) = +-1) no later translate
    contributes, so the coefficient of x^u is one of three values given the earlier ones; a pixel is tested when its
    last covering translate is set.  Complete search (first nonzero coefficient taken positive by symmetry)."""
    E = [(i, j) for i in range(ex) for j in range(ey)]; n = len(E)
    lam = min(F); s = F[lam]; assert abs(s) == 1
    pts = list(F.items()); last = {}
    for idx, u in enumerate(E):
        for p, c in pts: last[(p[0] + u[0], p[1] + u[1])] = idx
    chk = [[] for _ in range(n)]
    for z, idx in last.items(): chk[idx].append(z)
    val = {}; a = [0] * n; nodes = [0]
    def dfs(i, nz):
        nodes[0] += 1
        if limit is not None and nodes[0] > limit: raise RuntimeError("node limit")
        if i == n: return nz > 0
        u = E[i]; rest = val.get((lam[0] + u[0], lam[1] + u[1]), 0)
        ch = [s * (t - rest) for t in (-1, 0, 1)]
        if nz == 0: ch = [c for c in ch if c >= 0]
        for c in ch:
            if c:
                for p, v in pts:
                    z = (p[0] + u[0], p[1] + u[1]); val[z] = val.get(z, 0) + c * v
            if all(abs(val.get(z, 0)) <= 1 for z in chk[i]):
                a[i] = c
                if dfs(i + 1, nz + (c != 0)): return True
            if c:
                for p, v in pts:
                    z = (p[0] + u[0], p[1] + u[1]); val[z] -= c * v
            a[i] = 0
        return False
    if not dfs(0, 0): return None
    return {E[i]: a[i] for i in range(n) if a[i]}

def line_sums_zero(g, S):
    for a, b in S:
        sums = {}
        for (x, y), v in g.items():
            t = a * y - b * x; sums[t] = sums.get(t, 0) + v
        if any(sums.values()): return False
    return True

def rank_mod_p(S, M, N, p=2**61 - 1):
    """rank of the line-sum map on [0,M) x [0,N) modulo a prime (a lower bound for the rational rank)"""
    pix = [(x, y) for x in range(M) for y in range(N)]
    rows = []
    for a, b in S:
        lines = {}
        for i, (x, y) in enumerate(pix): lines.setdefault(a * y - b * x, []).append(i)
        for L in lines.values():
            r = [0] * len(pix)
            for i in L: r[i] = 1
            rows.append(r)
    rank = 0; ncol = len(pix); piv_rows = []
    for col in range(ncol):
        pr = next((i for i in range(rank, len(rows)) if rows[i][col] % p), None)
        if pr is None: continue
        rows[rank], rows[pr] = rows[pr], rows[rank]
        inv = pow(rows[rank][col], p - 2, p)
        rows[rank] = [(v * inv) % p for v in rows[rank]]
        for i in range(len(rows)):
            if i != rank and rows[i][col] % p:
                f = rows[i][col]; rows[i] = [(vi - f * vr) % p for vi, vr in zip(rows[i], rows[rank])]
        rank += 1
    return rank

def kernel_is_translates(S, M, N):
    """rational kernel dimension = |E| (then, the |E| translates being independent, they span the kernel)"""
    h, k = hk(S)
    return M * N - rank_mod_p(S, M, N) == (M - h) * (N - k)

print("== A. named examples")
S1 = [(0, 1), (2, 1), (1, 3), (1, 0), (3, -1), (1, -6)]
r = even_simple_cycle(S1); check(r is not None, "S1 = %s is an even simple cycle, I = %s" % (S1, r and r[1]))
F1 = ghost(S1); h, k = hk(S1); D1 = setD(*r); W1 = twoterm(F1, D1)
check((h, k) == (8, 12), "h, k = 8, 12")
check(not condition(D1, 9 - h, 14 - k) and fits((0, 1), 1, 2), "9 x 14: condition C fails (w = (0,1) in D)")
check(kernel_is_translates(S1, 9, 14) and find_ghost(F1, 1, 2) is None, "9 x 14: kernel = 2 translates, NO ghost: unique")
check(not condition(D1, 9 - h, 15 - k), "9 x 15: condition C fails")
check(condition(W1, 9 - h, 15 - k), "9 x 15: condition C' holds (no two-term binary ghost (x^w +- 1)F_S fits)")
P = {(0, 0): 1, (0, 1): 1, (0, 2): 1}; g = mul(P, F1)
xs = [z[0] for z in g]; ys = [z[1] for z in g]
check(all(abs(v) <= 1 for v in g.values()) and line_sums_zero(g, S1) and min(xs) >= 0 and max(xs) < 9
      and min(ys) >= 0 and max(ys) < 15, "9 x 15: g = (1 + y + y^2)F_S is a {-1,0,1} ghost inside the grid: NOT unique")
check(sum(P.values()) % 2 == 1, "P(1,1) = 3 is odd: g is not a sum of pairs (delta x^u + mu x^v)F_S (2024 Theorem 1 fails)")
S1d = [(0, 3), (2, 1), (1, 3), (1, 0), (3, -1), (1, -6)]
check(mul(P, F1) == mul({(0, 0): 1}, ghost(S1d)), "(1 + y + y^2)F_S = F_S' with (0,1) replaced by (0,3)")
check(any(abs(v) > 1 for v in ghost([(0, 2), (2, 1), (1, 3), (1, 0), (3, -1), (1, -6)]).values()),
      "with (0,2) the dilated set has a multiple point ((1,3)+(1,0) = (2,1)+(0,2))")
check(kernel_is_translates(S1, 9, 15), "9 x 15: kernel = 3 translates (exact rank)")

S2 = [(3, 1), (1, 2), (1, -1), (2, -3), (3, 2), (8, 3)]
r2 = even_simple_cycle(S2); check(r2 is not None, "S2 = %s is an even simple cycle" % S2)
F2 = ghost(S2); h2, k2 = hk(S2); D2 = setD(*r2); W2 = twoterm(F2, D2)
M2, N2 = h2 + 2, k2 + 3
P2 = {(0, 2): 1, (1, 0): -1, (1, 1): 1}; g2 = mul(P2, F2)
check(all(abs(v) <= 1 for v in g2.values()) and line_sums_zero(g2, S2),
      "S2 on %d x %d: g = (y^2 - x + xy)F_S is a {-1,0,1} ghost (P(1,1) = 1, odd)" % (M2, N2))
check(condition(W2, 2, 3) and not condition(D2, 2, 3), "S2 on %d x %d: C' holds, C fails, NOT unique" % (M2, N2))
check(find_ghost(F2, 2, 2) is None and kernel_is_translates(S2, M2 - 1 + 1, N2 - 1),
      "S2 on %d x %d: unique (exact), though C fails" % (M2, N2 - 1))

print("== B. corrected Lemma 1 against direct computation")
nb = 0; good = True
for S in (S1, S2):
    F = ghost(S); I, J = even_simple_cycle(S)
    for w in setD(I, J) | {(x, y) for x in range(-12, 13) for y in range(-12, 13)} - {(0, 0)}:
        direct = {sg for sg in (1, -1) if all(abs(v) <= 1 for v in mul({w: 1, (0, 0): sg}, F).values())}
        good = good and direct == lemma1_corrected(F, w); nb += 1
check(good, "corrected Lemma 1 agrees with the direct computation for %d shifts" % nb)

print("== C. random comparison (seeded)")
random.seed(20261129)
def rand_cycle(d, R):
    for _ in range(1000):
        base = []
        while len(base) < d - 1:
            a, b = random.randint(0, R), random.randint(-R, R)
            if (a, b) != (0, 0) and gcd(a, b) == 1 and norm((a, b)) == (a, b) and (a, b) not in base: base.append((a, b))
        opts = set()
        for c in product((1, -1), repeat=d - 1):
            v = (sum(ci * u[0] for ci, u in zip(c, base)), sum(ci * u[1] for ci, u in zip(c, base)))
            if v != (0, 0) and gcd(*v) == 1 and max(map(abs, v)) <= 3 * R: opts.add(norm(v))
        opts = sorted(v for v in opts if v not in base)
        if not opts: continue
        S = base + [random.choice(opts)]
        rr = even_simple_cycle(S)
        if rr: return S, rr
for d, R, ncyc in ((4, 4, 150), (6, 3, 120), (6, 4, 80)):
    stats = {}; seen = set(); ifhalf = True; necessary = True; parity_odd = 0; nonuniq = 0; dis = []
    lemma_ok_cycles = 0; thm2_on_lemma_ok = True; blocking_ok = True; twoclass = 0; parity_thm_ok = True
    while len(seen) < ncyc:
        S, (I, J) = rand_cycle(d, R)
        if tuple(sorted(S)) in seen: continue
        seen.add(tuple(sorted(S)))
        F = ghost(S); D = setD(I, J); W = twoterm(F, D)
        lemma_ok = (W == D); lemma_ok_cycles += lemma_ok
        classes = {(a % 2, b % 2) for a, b in S}     # Theorem 3: at most two classes mod 2  =>  W_S = D
        if len(classes) <= 2:
            twoclass += 1
            if not lemma_ok: parity_thm_ok = False
        for ex in range(1, 9):
            for ey in range(1, 9):
                if ex * ey > 20: continue
                c, cp = condition(D, ex, ey), condition(W, ex, ey)
                gh = find_ghost(F, ex, ey, limit=10**6); u = gh is None
                if not u:
                    nonuniq += 1; parity_odd += sum(gh.values()) % 2
                stats[(c, cp, u)] = stats.get((c, cp, u), 0) + 1
                if c and not u: ifhalf = False
                if u and not cp: necessary = False
                if c != u and len(dis) < 3: dis.append((S, ex, ey))
                if lemma_ok and c != u: thm2_on_lemma_ok = False
                if not c:  # Proposition 4: some u != v in E whose double pixels lie in each other's translate
                    ld = next(p for p, v in F.items() if abs(v) == 2)
                    E = [(i, j) for i in range(ex) for j in range(ey)]
                    def inside(z, v): return F.get((z[0] - v[0], z[1] - v[1]), 0) != 0
                    if not any(uu != vv and inside((ld[0] + uu[0], ld[1] + uu[1]), vv) and inside((ld[0] + vv[0], ld[1] + vv[1]), uu)
                               for uu in E for vv in E): blocking_ok = False
    print("d = %d, |entries| <= %d, %d cycles, grids with (M-h)(N-k) <= 20:" % (d, R, len(seen)))
    for key in sorted(stats): print("   C=%-5s C'=%-5s unique=%-5s : %d" % (key + (stats[key],)))
    print("   ghosts found with P(1,1) odd: %d of %d; sample disagreements (S, M-h, N-k): %s" % (parity_odd, nonuniq, dis))
    check(ifhalf, "d = %d: C => unique on every grid tested (the 'if' half)" % d)
    print("   cycles with W_S = D minus 0 (Lemma 1 true for S): %d of %d" % (lemma_ok_cycles, len(seen)))
    print("   cycles whose directions use at most two classes mod 2: %d" % twoclass)
    check(parity_thm_ok, "d = %d: every such cycle has W_S = D (Theorem 3)" % d)
    check(thm2_on_lemma_ok, "d = %d: on those cycles C <=> unique on every grid tested (Theorem 2')" % d)
    check(necessary, "d = %d: unique => C' on every grid tested" % d)
    check(blocking_ok, "d = %d: whenever C fails, two translates block each other's double pixels (no two-pixel certificate)" % d)
print("runtime %.1f s" % (time.time() - T0))
print("ALL OK" if ok else "SOME CHECK FAILED")
