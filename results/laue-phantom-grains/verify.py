"""Exact checks for results/laue-phantom-grains (claude-opus-5-5, 2026-11-29).

Run from the repository root, one mode at a time:

  lean/capped.sh -m 4G python3 results/laue-phantom-grains/verify.py            # default, ~3 min
  lean/capped.sh -m 6G python3 results/laue-phantom-grains/verify.py --finite   # finite maxima, ~4 min
  lean/capped.sh -m 2G python3 results/laue-phantom-grains/verify.py --detector # detector statistics, ~3 min
  lean/capped.sh -m 4G uv run --offline --with numpy python results/laue-phantom-grains/verify.py --cert
                                                                                 # T2 certificate runs, ~5 min

Default mode (standard library, exact integer and rational arithmetic):
  A. twin-variant counts at cutoffs 20, 50, 100 (P, I, F) by direct computation of primitive images,
     against the closed rule of Theorem 2 and the numbers checked in Lean (Check.lean);
  B. the domination lemma at cutoff 100: every relative of prime-power index p^a (a >= 2) explains a
     subset of what the index-p relative with the same tangent point explains;
  C. the conic structure: index-p grain classes <-> points of x^2+y^2+z^2 = 0 over F_p (p <= 13);
  D. exact limits by p-adic refinement trees: L(s), the twin values 9/27, 15/27, 19/27, 21/27, the
     twin-cluster scenarios, and a direct-count convergence check at M = 1600;
  E. the exhaustive extremal search for c*(2), c*(3), c*(4) (reduction of PROOF.md section 4).
--finite: exact maxima over all k-sets (k <= 4) of present orientations at finite cutoffs.
--detector: phantom scores on the illustrative detector (random rational poses, exact tests).
--cert: the T2 per-pattern branch-and-bound certificate on synthetic patterns (numpy, floating point
        with outward margins).
"""
import sys, time, random
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, permutations, combinations
from math import gcd, isqrt, prod

# ----------------------------------------------------------------------------------------------
# integer geometry
# ----------------------------------------------------------------------------------------------

def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def cross(u, v):
    a, b, c = u
    x, y, z = v
    return (b * z - c * y, c * x - a * z, a * y - b * x)


def primitive(h):
    g = gcd(*h)
    h = tuple(x // g for x in h)
    for x in h:
        if x:
            return h if x > 0 else tuple(-y for y in h)
    return h


def weight(h, kind):
    x, y, z = h
    ok = kind == 'P' or (kind == 'I' and (x + y + z) % 2 == 0) or (
        kind == 'F' and x % 2 == y % 2 == z % 2)
    return 1 if ok else 2


def height(h, kind):
    """Squared length of the first allowed harmonic of the primitive vector h."""
    return dot(h, h) * weight(h, kind) ** 2


def lines(M, kind):
    r = isqrt(M)
    return [h for h in product(range(-r, r + 1), repeat=3)
            if h > (0, 0, 0) and gcd(*h) == 1 and height(h, kind) <= M]


def quat_matrix(q):
    a, b, c, d = q
    rows = ((a*a+b*b-c*c-d*d, 2*(b*c-a*d), 2*(b*d+a*c)),
            (2*(b*c+a*d), a*a-b*b+c*c-d*d, 2*(c*d-a*b)),
            (2*(b*d-a*c), 2*(c*d+a*b), a*a-b*b-c*c+d*d))
    g = gcd(*(x for row in rows for x in row))
    return tuple(tuple(x // g for x in row) for row in rows), dot(q, q) // g


def mul(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)) for i in range(3))


def T(A):
    return tuple(zip(*A))


def det3(A):
    return dot(A[0], cross(A[1], A[2]))


def signed_perms(proper_only=True):
    out = []
    for p in permutations(range(3)):
        for sg in product((1, -1), repeat=3):
            A = tuple(tuple(sg[i] if p[i] == j else 0 for j in range(3)) for i in range(3))
            if not proper_only or det3(A) == 1:
                out.append(A)
    return out


O = signed_perms(True)
Oh = signed_perms(False)


def rotations_of_index(s):
    """All integer B with B B^T = s^2 I, det s^3 and content 1 (R = B/s has coincidence index s)."""
    found = set()
    for N in (s, 2 * s, 4 * s):
        r = isqrt(N)
        for q in product(range(-r, r + 1), repeat=4):
            if dot(q, q) == N and gcd(*q) == 1:
                B, den = quat_matrix(q)
                if den == s:
                    found.add(B)
    return sorted(found)


def grain_key(B):
    """Canonical representative of the right coset B O: grains with the same predicted line set."""
    return min(mul(B, h) for h in O)


def grain_classes(s):
    return sorted({grain_key(B) for B in rotations_of_index(s)})


def factor(n):
    out, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def tangent_point(B, p):
    for j in range(3):
        col = tuple(B[i][j] % p for i in range(3))
        if any(col):
            inv = pow(next(x for x in col if x), -1, p)
            return tuple(y * inv % p for y in col)


def explained_set(B, L, Lset):
    """Phantom lines v of L whose grain image prim(R^{-1} v) = prim(B^T v) is again on the list."""
    out = set()
    for v in L:
        w = primitive(tuple(B[0][j] * v[0] + B[1][j] * v[1] + B[2][j] * v[2] for j in range(3)))
        if w in Lset:
            out.add(v)
    return out


DIAG = [(1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)]


def twinB(a):
    """3 x (half turn about the body diagonal a)."""
    return tuple(tuple(2 * a[i] * a[j] - (3 if i == j else 0) for j in range(3)) for i in range(3))


TWINS = [twinB(a) for a in DIAG]

# ----------------------------------------------------------------------------------------------
# A. twin counts
# ----------------------------------------------------------------------------------------------

LEAN_COUNTS = {('P', 20): [157, 55, 89, 111, 121], ('I', 20): [85, 31, 50, 63, 70],
               ('F', 20): [49, 16, 27, 33, 34], ('P', 50): [625, 205, 339, 427, 469],
               ('I', 50): [325, 109, 183, 231, 253], ('F', 50): [133, 43, 70, 88, 97],
               ('P', 100): [1729, 577, 955, 1207, 1333], ('I', 100): [889, 295, 491, 621, 685],
               ('F', 100): [433, 139, 227, 289, 325]}


def check_twin_counts():
    for (kind, M), row in LEAN_COUNTS.items():
        L = lines(M, kind)
        Ls = set(L)
        sets = [explained_set(B, L, Ls) for B in TWINS]
        direct = [len(L)] + [len(set().union(*sets[:j])) for j in range(1, 5)]
        rule = [len(L)] + [sum(1 for v in L if any(dot(a, v) % 3 == 0 for a in DIAG[:j])
                               or 9 * height(v, kind) <= M) for j in range(1, 5)]
        assert direct == rule == row, (kind, M, direct, rule, row)
        # the rule of Theorem 2, line by line
        for j in range(1, 5):
            U = set().union(*sets[:j])
            for v in L:
                assert (v in U) == (any(dot(a, v) % 3 == 0 for a in DIAG[:j]) or 9 * height(v, kind) <= M)
    print('A. twin counts at M = 20, 50, 100 (P, I, F) agree with the rule and with Check.lean:')
    for key, row in LEAN_COUNTS.items():
        print('   %s M=%d lines=%d  k=1..4: %s' % (key[0], key[1], row[0], row[1:]))

# ----------------------------------------------------------------------------------------------
# B. domination lemma
# ----------------------------------------------------------------------------------------------

def check_domination(M=100):
    prime_class = {}
    for p in (3, 5):
        for B in grain_classes(p):
            prime_class[(p, tangent_point(B, p))] = B
    n = 0
    for kind in 'PIF':
        L = lines(M, kind)
        Ls = set(L)
        base = {key: explained_set(B, L, Ls) for key, B in prime_class.items()}
        for s, p in ((9, 3), (27, 3), (25, 5)):
            for B in grain_classes(s):
                u = tangent_point(B, p)
                sub = explained_set(B, L, Ls)
                assert sub <= base[(p, u)], (kind, s, B)
                n += 1
    # strictness used in PROOF section 4(b): every index-9 class R' with tangent point u has residues
    # v = u (mod 3) with V_3(R', v) = 1
    for B in grain_classes(9):
        u = tangent_point(B, 3)
        assert any(min(vcap(sum(B[i][j] * (u[i] + 3 * d[i]) for i in range(3)) % 81, 3, 4) for j in range(3)) == 1
                   for d in product(range(27), repeat=3))
    print(f'B. domination: all {n} grain classes of index 9, 27, 25 explain subsets of the index-3 or -5 class with',
          'the same tangent point (P, I, F lists at M = %d);' % M,
          'each index-9 class has residues on its own tangent point with V_3 = 1.')

# ----------------------------------------------------------------------------------------------
# C. conic structure
# ----------------------------------------------------------------------------------------------

def check_conic():
    for p in (3, 5, 7, 11, 13):
        cl = grain_classes(p)
        tps = [tangent_point(B, p) for B in cl]
        conic = {u for u in product(range(p), repeat=3) if any(u) and dot(u, u) % p == 0
                 and next(x for x in u if x) == 1}
        assert len(cl) == p + 1 and sorted(tps) == sorted(conic) and len(set(tps)) == p + 1
        # B^T v = 0 mod p  iff  u . v = 0 mod p (rank one reduction)
        for B, u in zip(cl, tps):
            for v in product(range(p), repeat=3):
                Bv = [sum(B[i][j] * v[i] for i in range(3)) % p for j in range(3)]
                assert (not any(Bv)) == (dot(u, v) % p == 0)
    print('C. index-p grain classes correspond one-to-one to the p+1 points of the conic x^2+y^2+z^2=0 mod p',
          '(p = 3, 5, 7, 11, 13); B^T v = 0 mod p iff v lies on the tangent line.')

# ----------------------------------------------------------------------------------------------
# D. exact limits by p-adic refinement
# ----------------------------------------------------------------------------------------------

def vcap(x, p, cap):
    if x == 0:
        return cap
    v = 0
    while x % p == 0 and v < cap:
        x //= p
        v += 1
    return v


def local_law(members, p):
    """Joint law of V_p(R) = min(2a, v_p(gcd(B^T v))) over members with p | s, v uniform over
    residues primitive at p. Refines residues mod p^j only while some value is undetermined."""
    idx = [i for i, (B, s) in enumerate(members) if s % p == 0]
    caps = [2 * factor(members[i][1])[p] for i in idx]
    Bs = [members[i][0] for i in idx]
    law = Counter()
    stack = [(v, 1) for v in product(range(p), repeat=3) if any(v)]
    while stack:
        v, j = stack.pop()
        mod = p ** j
        vals = []
        more = False
        for B, cap in zip(Bs, caps):
            m = min(vcap((B[0][c] * v[0] + B[1][c] * v[1] + B[2][c] * v[2]) % mod, p, j) for c in range(3))
            if m < j or j >= cap:
                vals.append(min(m, cap))
            else:
                more = True
                break
        if more:
            for d in product(range(p), repeat=3):
                stack.append((tuple(v[c] + d[c] * mod for c in range(3)), j + 1))
        else:
            law[tuple(vals)] += F(1, p ** (3 * (j - 1)) * (p ** 3 - 1))
    assert sum(law.values()) == 1
    return idx, [c // 2 for c in caps], law


def value_law(members):
    """Law of max_R min(1, r_R(v))^3 (r_R = prod_p p^(V_p - a_p)) as a dict value -> probability."""
    primes = sorted({p for _, s in members for p in factor(s)})
    locs = [local_law(members, p) for p in primes]
    law = defaultdict(F)
    for combo in product(*[list(l[2].items()) for l in locs]):
        w = F(1)
        r = [F(1)] * len(members)
        for p, (idx, avals, _), (tup, pr) in zip(primes, locs, combo):
            w *= pr
            for i, a, V in zip(idx, avals, tup):
                r[i] *= F(p) ** (V - a)
        law[min(F(1), max(r)) ** 3] += w
    return dict(law)


def limit(members):
    return sum(v * w for v, w in value_law(members).items())


def L_formula(s):
    """Closed form of laue-wrong-orientation PROOF section 2."""
    def vlaw(p, a):
        den = 1 - F(1, p ** 3)
        tails = [F(1)]
        for t in range(1, 2 * a + 1):
            tails.append((1 - F(1, p * p)) / (p ** t * den) if t <= a else (1 - F(1, p)) / (p ** (2 * t - a) * den))
        tails.append(F(0))
        return {F(p) ** (t - a): tails[t] - tails[t + 1] for t in range(2 * a + 1)}
    tot = F(0)
    for ch in product(*[vlaw(p, a).items() for p, a in factor(s).items()]):
        tot += prod(m for x, m in ch) * min(1, prod(x for x, m in ch)) ** 3
    return tot


def reduce_mat(B):
    g = gcd(*(x for row in B for x in row))
    B = tuple(tuple(x // g for x in row) for row in B)
    return B, isqrt(sum(x * x for x in B[0]))


def compose(*Bs):
    M = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    for B in Bs:
        M = mul(M, B)
    return reduce_mat(M)


def check_limits():
    for s in (3, 5, 7, 9, 11, 13, 15, 21, 25, 27, 33, 35):
        assert limit([(rotations_of_index(s)[0], s)]) == L_formula(s), s
    tw = [(B, 3) for B in TWINS]
    vals = [limit(tw[:k]) for k in range(1, 5)]
    assert vals == [F(9, 27), F(15, 27), F(19, 27), F(21, 27)]
    print('D. L(s) from the refinement tree equals the closed formula for s in {3,...,35};',
          'k twins: %s' % [str(v) for v in vals])
    # scenarios (P = parent = identity; T_i the four twins)
    I3 = (((1, 0, 0), (0, 1, 0), (0, 0, 1)), 1)
    Tw = [(B, 3) for B in TWINS]
    T12, T13 = compose(TWINS[0], TWINS[1]), compose(TWINS[0], TWINS[2])
    def cov(Q, S):
        return limit([compose(T(Q[0]), g[0]) for g in S])
    scen = [('Sigma9 pair {T1,T2}, phantom P', I3, Tw[:2], F(5, 9)),
            ('{T1,T2,T3}, phantom P', I3, Tw[:3], F(19, 27)),
            ('{T1..T4}, phantom P', I3, Tw, F(7, 9)),
            ('{P,T1}, phantom sibling T2', Tw[1], [I3, Tw[0]], F(1, 3)),
            ('{P,T1}, phantom twin-of-twin T1T2', T12, [I3, Tw[0]], F(1, 3)),
            ('{P,T1,T2}, phantom T3', Tw[2], [I3, Tw[0], Tw[1]], F(1, 3)),
            ('{T1T2,T1T3}, phantom T1', Tw[0], [T12, T13], F(5, 9)),
            ('{T1T2,T1T3}, phantom P', I3, [T12, T13], F(5, 27))]
    for name, Q, S, expect in scen:
        c = cov(Q, S)
        assert c == expect, (name, c)
        print('   %-38s c = %s' % (name, c))
    # convergence: direct counts at M = 1600 for the P list
    M = 1600
    L = lines(M, 'P')
    Ls = set(L)
    sets = [explained_set(B, L, Ls) for B in TWINS]
    fr = [F(len(set().union(*sets[:k])), len(L)) for k in range(1, 5)]
    for k in range(4):
        assert abs(fr[k] - vals[k]) < F(1, 100)
    print('   direct P counts at M = 1600 (%d lines): %s' % (len(L), [round(float(x), 4) for x in fr]))

# ----------------------------------------------------------------------------------------------
# E. exhaustive extremal search for the limits c*(2), c*(3), c*(4)
# ----------------------------------------------------------------------------------------------

def small_set(threshold):
    """All odd s > 1 with L(s) >= threshold (L(s) <= 1/q(s), q(s) the largest prime-power factor)."""
    qmax = int(1 / threshold)
    pps = []
    for p in range(3, qmax + 1, 2):
        if all(p % d for d in range(3, isqrt(p) + 1, 2)):
            pps.append([p ** a for a in range(1, 20) if p ** a <= qmax])
    out = []
    for choice in product(*[[1] + pw for pw in pps]):
        s = prod(choice)
        if s > 1 and L_formula(s) >= threshold:
            out.append(s)
    return sorted(out)


def tangent_union(p, m):
    return F(m * (p + 1) - m * (m - 1) // 2, p * p + p + 1)


def expect_max(law, others):
    ys = [{F(1): tangent_union(p, m), F(1, p ** 3): 1 - tangent_union(p, m)} for p, m in others]
    tot = F(0)
    for combo in product(law.items(), *[y.items() for y in ys]):
        w = F(1)
        v = F(0)
        for val, pr in combo:
            w *= pr
            v = max(v, val)
        tot += w * v
    return tot


def check_extremal():
    target = {1: F(1, 3), 2: F(5, 9), 3: F(19, 27), 4: F(7, 9)}
    small = {k: small_set(target[k] - target[k - 1]) for k in (2, 3, 4)}
    assert small == {2: [3], 3: [3, 5], 4: [3, 5, 7, 9, 11, 13, 15]}, small
    print('E. reduction: members with L(s) below c*(k) - c*(k-1) cannot reach the target; remaining indices',
          small)
    # prime powers p^a (a >= 2) are dominated (section B), so the (3,5)-part uses indices 3, 5, 15;
    # primes 7, 11, 13 enter through the number of distinct classes (tangent-line unions).
    cl = [(B, s) for s in (3, 5, 15) for B in grain_classes(s)]
    index = {B: i for i, (B, s) in enumerate(cl)}
    perms = [[index[grain_key(mul(mul(sig, B), T(sig)))] for B, s in cl] for sig in Oh]
    def canon(sub):
        return min(tuple(sorted(p[i] for i in sub)) for p in perms)
    cache = {}
    for k in (2, 3, 4):
        allowed35 = [i for i, (B, s) in enumerate(cl) if s in small[k]]
        big = [p for p in (7, 11, 13) if p in small[k]]
        best = []
        for j in range(k + 1):
            subs = sorted({canon(c) for c in combinations(allowed35, j)}) if j else [()]
            splits = [m for m in product(range(k - j + 1), repeat=len(big)) if sum(m) == k - j]
            for sub in subs:
                if sub not in cache:
                    cache[sub] = value_law([cl[i] for i in sub]) if sub else {F(0): F(1)}
                for m in splits:
                    others = [(p, mp) for p, mp in zip(big, m) if mp]
                    best.append((expect_max(cache[sub], others), [cl[i][1] for i in sub], m))
        best.sort(key=lambda x: -x[0])
        assert best[0][0] == target[k] and best[0][1] == [3] * k
        assert len(best) == 1 or best[1][0] < target[k]
        runner = ('runner-up %s %s %s' % best[1]) if len(best) > 1 else 'no other configuration'
        print('   k=%d: %d configurations; max %s attained only by %d distinct twin classes; %s'
              % (k, len(best), best[0][0], k, runner))

# ----------------------------------------------------------------------------------------------
# F. TRF-03: exact ranks of the covariance-projection map
# ----------------------------------------------------------------------------------------------

def rank_frac(rows):
    rows = [[F(x) for x in r] for r in rows]
    rk, col = 0, 0
    ncol = len(rows[0])
    while rk < len(rows) and col < ncol:
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] != 0), None)
        if piv is None:
            col += 1
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i][col] != 0:
                f = rows[i][col] / rows[rk][col]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[rk])]
        rk += 1
        col += 1
    return rk


def cov_rows(n):
    """Rows of Sigma -> P Sigma P (P = |n|^2 I - n n^T) on the 6 symmetric coordinates."""
    P = [[(dot(n, n) if i == j else 0) - n[i] * n[j] for j in range(3)] for i in range(3)]
    basis = []
    for i in range(3):
        for j in range(i, 3):
            E = [[0] * 3 for _ in range(3)]
            E[i][j] = E[j][i] = 1
            basis.append(E)
    out = []
    for a in range(3):
        for b in range(a, 3):
            out.append([sum(P[a][x] * E[x][y] * P[y][b] for x in range(3) for y in range(3)) for E in basis])
    return out


def check_trf03(trials=300):
    rng = random.Random(3)
    def rnd():
        while True:
            v = tuple(rng.randint(-4, 4) for _ in range(3))
            if any(v):
                return v
    par = lambda u, v: not any(cross(u, v))
    n2 = n3 = 0
    for _ in range(trials):
        a, b = rnd(), rnd()
        if par(a, b):
            continue
        assert rank_frac(cov_rows(a) + cov_rows(b)) == 5
        K = [[a[i] * b[j] + b[i] * a[j] for j in range(3)] for i in range(3)]
        coords = [K[i][j] for i in range(3) for j in range(i, 3)]
        for row in cov_rows(a) + cov_rows(b):
            assert sum(x * y for x, y in zip(row, coords)) == 0
        n2 += 1
        c = rnd() if rng.random() < 0.5 else tuple(x + y for x, y in zip(a, b))   # half the triples coplanar
        if par(a, c) or par(b, c):
            continue
        assert rank_frac(cov_rows(a) + cov_rows(b) + cov_rows(c)) == 6
        n3 += 1
    print(f'F. TRF-03: rank 5 with kernel sym(n1 n2^T) for {n2} non-parallel pairs; rank 6 for {n3} pairwise',
          'non-parallel triples (about half of them coplanar).')

# ----------------------------------------------------------------------------------------------
# --finite: exact maxima over k-sets at finite cutoffs
# ----------------------------------------------------------------------------------------------

def signed_square(u, v):
    t = dot(u, v)
    return F(t * abs(t), dot(u, u) * dot(v, v))


def signature(h, v, w):
    c = tuple(signed_square(u, w) for u in (h, v, cross(h, v)))
    return max(c, tuple(-x for x in c))


def frame_matrix(h, v, K, Lv):
    """Primitive integer multiple of the proper rotation S with S h || K, S v || Lv, if rational."""
    n1, m1, n2, m2 = dot(h, h), dot(K, K), dot(v, v), dot(Lv, Lv)
    if isqrt(n1 * m1) ** 2 != n1 * m1 or isqrt(n2 * m2) ** 2 != n2 * m2:
        return None
    r1, r2 = F(n1, m1), F(n2, m2)
    a, b = isqrt(r1.numerator), isqrt(r1.denominator)
    c, d = isqrt(r2.numerator), isqrt(r2.denominator)
    u, w = cross(h, v), cross(K, Lv)
    e, f = cross(v, u), cross(u, h)
    S = tuple(tuple(a*d*K[i]*e[j] + b*c*Lv[i]*f[j] + a*c*w[i]*u[j] for j in range(3)) for i in range(3))
    return reduce_mat(S)


def all_match_sets(L):
    """Every rotation R notin O with at least two phantom lines explained, as bitset -> index s (0 if
    irrational). S maps a source frame (h, v) of phantom lines to a target frame of grain lines; R = S^-1.
    Source pairs are unreduced; the target's first line is put in sorted form (right action of O)."""
    index = {v: i for i, v in enumerate(L)}
    tframes = defaultdict(list)
    for k in L:
        if tuple(sorted(map(abs, k), reverse=True)) != k:
            continue
        for l in L:
            if l != k:
                for sg in (1, -1):
                    ll = tuple(sg * x for x in l)
                    tframes[signed_square(k, ll)].append((k, ll))
    tsig = {}
    for fr in tframes.values():
        for (k, l) in fr:
            S = {signature(k, l, w) for w in L}
            tsig[(k, l, 1)] = S
            tsig[(k, l, -1)] = {max((-x, -y, z), (x, y, -z)) for x, y, z in S}
    out = {}
    for h in L:
        for v in L:
            if v == h or signed_square(h, v) not in tframes:
                continue
            ssig = {signature(h, v, w): index[w] for w in L}
            sset = set(ssig)
            for (k, l) in tframes[signed_square(h, v)]:
                for gs in (1, -1):
                    common = sset & tsig[(k, l, gs)]
                    if len(common) < 2:
                        continue
                    bits = 0
                    for c in common:
                        bits |= 1 << ssig[c]
                    if bits in out:
                        continue
                    fm = frame_matrix(h, v, tuple(gs * x for x in k), tuple(gs * x for x in l))
                    if fm is not None and fm[1] == 1:
                        continue
                    out[bits] = fm[1] if fm else 0
    return out


def best_union(items, k):
    """Exact max |union| over k distinct members (bitsets) and all maximizers (branch and bound)."""
    items = sorted(items, key=lambda x: -bin(x[1]).count('1'))
    bits = [b for _, b in items]
    sizes = [bin(b).count('1') for b in bits]
    n = len(bits)
    best = [-1, []]

    def rec(start, depth, U, chosen):
        cu = bin(U).count('1')
        r = k - depth
        if r == 0:
            if cu > best[0]:
                best[0], best[1] = cu, [tuple(chosen)]
            elif cu == best[0]:
                best[1].append(tuple(chosen))
            return
        if n - start < r:
            return
        gains = sorted((bin(bits[j] & ~U).count('1') for j in range(start, n)), reverse=True)
        if cu + sum(gains[:r]) < best[0]:
            return
        for j in range(start, n - r + 1):
            if cu + r * sizes[j] < best[0]:
                break
            g = bin(bits[j] & ~U).count('1')
            if cu + g + (r - 1) * sizes[j] < best[0]:
                continue
            chosen.append(items[j][0])
            rec(j + 1, depth + 1, U | bits[j], chosen)
            chosen.pop()

    rec(0, 0, 0, [])
    return best[0], best[1]


def exact_small(kind, M):
    """Exact max over k-sets (k <= 4) using every rotation with >= 2 explained lines; rotations with a
    single explained line can add any one further line."""
    L = lines(M, kind)
    sets = all_match_sets(L)
    items = [((i, s), b) for i, (b, s) in enumerate(sets.items())]
    res = {0: (0, [])}
    for k in range(1, 5):
        val, wits = best_union(items, k)
        val = max([val] + [min(res[k - j][0] + j, len(L)) for j in range(1, k + 1)])
        res[k] = (val, sorted({tuple(sorted(s for _, s in w)) for w in wits}))
    return len(L), res


def matrix_key(rows):
    (a, b, c), (d, e, f), (g, h, i) = rows
    s = isqrt(a*a + b*b + c*c)
    q = (s + a + e + i, h - f, c - g, d - b)
    if not any(q):
        q = (0, *next(v for v in ((a + s, d, g), (b, e + s, h), (c, f, i + s)) if any(v)))
    gq = gcd(*q)
    return tuple(sorted((abs(x) // gq for x in q), reverse=True))


def seed_keys(H):
    """Quaternion keys of every rotation with two matches in one ordered shell pair
    (laue-wrong-orientation PROOF section 5)."""
    shells = defaultdict(list)
    for h in H:
        shells[dot(h, h)].append(h)
    buckets = defaultdict(lambda: defaultdict(list))
    for n, pts in shells.items():
        for h in pts:
            if tuple(sorted(map(abs, h), reverse=True)) != h:
                continue
            for v in pts:
                if v != h:
                    t = dot(h, v)
                    buckets[n][F(abs(t), n)].append((h, v if t >= 0 else tuple(-x for x in v)))
    keys = set()
    for n, angles in buckets.items():
        for m, others in buckets.items():
            if m < n or isqrt(n * m) ** 2 != n * m:
                continue
            for ang in angles.keys() & others.keys():
                for h, v in angles[ang]:
                    for k, l in others[ang]:
                        for sg in (1, -1):
                            for rel in ((1, -1) if not ang else (1,)):
                                fm = frame_matrix(h, v, tuple(sg * x for x in k), tuple(sg * rel * x for x in l))
                                keys.add(matrix_key(fm[0]))
    return keys


def plane_max(points):
    """Largest number of list lines in one plane (first line reduced by cubic symmetry)."""
    best = 0
    for h in points:
        if tuple(sorted(map(abs, h), reverse=True)) != h:
            continue
        cnt = Counter(primitive(cross(h, v)) for v in points if v != h)
        best = max(best, (max(cnt.values()) if cnt else 0) + 1)
    return best


def seeded(kind, M):
    """Seed + threshold method: all grain classes scoring > t = max(B0, Z + 1) are rational seeds."""
    L = lines(M, kind)
    Ls = set(L)
    index = {v: i for i, v in enumerate(L)}
    ns = {dot(h, h) for h in L}
    B0 = sum(isqrt(n * m) ** 2 == n * m for n in ns for m in ns)
    Z = plane_max(L)
    t = max(B0, Z + 1)
    def bits_of(B):
        b = 0
        for v in explained_set(B, L, Ls):
            b |= 1 << index[v]
        return b
    classes = {}
    for key in seed_keys(L):
        B, s = quat_matrix(key)
        if s == 1 or bin(bits_of(B)).count('1') <= t:
            continue
        for p in permutations(key):
            for sg in product((1, -1), repeat=4):
                Bq, _ = quat_matrix(tuple(x * y for x, y in zip(p, sg)))
                for g in O:
                    gk = grain_key(mul(g, Bq))
                    if gk not in classes:
                        classes[gk] = (s, bits_of(gk))
    items = [((c, s), b) for c, (s, b) in classes.items()]
    res = {0: (0, [])}
    for k in range(1, 5):
        val, wits = best_union(items, k)
        res[k] = (val, sorted({tuple(sorted(s for _, s in w)) for w in wits}))
    pop = lambda b: bin(b).count('1')
    cache = {}
    for k in range(1, 5):
        val = res[k][0]
        for j in range(1, k + 1):
            # a k-set with j members of score <= t has union <= |U| + j min(t, g(U)), U the union of the
            # other k - j members (candidates) and g(U) the largest gain of a non-candidate over U
            if res[k - j][0] + j * t <= val:
                continue
            for ch in combinations(items, k - j):
                U = 0
                for _, b in ch:
                    U |= b
                if pop(U) + j * t <= val:
                    continue
                if U not in cache:
                    W = [v for v in L if not (U >> index[v]) & 1]
                    cache[U] = residual_gain(L, W, Ls, index, set(classes))
                assert pop(U) + j * min(t, cache[U]) <= val, (kind, M, k, j)
    return len(L), res, t


def residual_gain(L, W, Ls, index, skip):
    """Upper bound on |A(R) cap W| over all rotations R outside O and outside the classes in skip:
    irrational R gives at most Z_W + 1 (plane argument); a rational R with more than B0(W) matches in W
    has two in one ordered shell pair and is generated below as a seed."""
    if not W:
        return 0
    Zw = plane_max_all(W)
    nsW, nsL = {dot(h, h) for h in W}, {dot(h, h) for h in L}
    B0w = sum(isqrt(n * m) ** 2 == n * m for n in nsW for m in nsL)
    tgt = defaultdict(lambda: defaultdict(list))
    for k in L:
        if tuple(sorted(map(abs, k), reverse=True)) != k:
            continue
        for l in L:
            if l != k and dot(l, l) == dot(k, k):
                t = dot(k, l)
                tgt[dot(k, k)][F(abs(t), dot(k, k))].append((k, l if t >= 0 else tuple(-x for x in l)))
    shW = defaultdict(list)
    for h in W:
        shW[dot(h, h)].append(h)
    Wbits = 0
    for h in W:
        Wbits |= 1 << index[h]
    best, seen = 0, set()
    for n, pts in shW.items():
        for h in pts:
            for v in pts:
                if v == h:
                    continue
                t = dot(h, v)
                vv = v if t >= 0 else tuple(-x for x in v)
                ang = F(abs(t), n)
                for m in nsL:
                    if isqrt(n * m) ** 2 != n * m or ang not in tgt[m]:
                        continue
                    for k, l in tgt[m][ang]:
                        for sg in (1, -1):
                            for rel in ((1, -1) if not ang else (1,)):
                                Sm, s = frame_matrix(h, vv, tuple(sg * x for x in k), tuple(sg * rel * x for x in l))
                                if s == 1 or Sm in seen:
                                    continue
                                seen.add(Sm)
                                BR = T(Sm)
                                if grain_key(BR) in skip:
                                    continue
                                b = 0
                                for x in explained_set(BR, W, Ls):
                                    b |= 1 << index[x]
                                best = max(best, bin(b).count('1'))
    return max(Zw + 1, B0w, best)


def plane_max_all(points):
    best = 0
    for h in points:
        cnt = Counter(primitive(cross(h, v)) for v in points if v != h)
        best = max(best, (max(cnt.values()) if cnt else 0) + 1)
    return best


def finite_tables():
    print('Finite cutoffs: exact max over all k-sets of present orientations of the number of phantom lines'
          ' they explain (lines / k=1 / k=2 / k=3 / k=4; maximizing index types in brackets)')
    cells = [('P', 10, 'small'), ('P', 20, 'small'), ('P', 30, 'seed'), ('P', 50, 'seed'), ('P', 100, 'seed'),
             ('I', 10, 'small'), ('I', 20, 'small'), ('I', 30, 'seed'), ('I', 50, 'seed'), ('I', 100, 'seed'),
             ('F', 10, 'small'), ('F', 20, 'small'), ('F', 30, 'small'), ('F', 50, 'seed'), ('F', 100, 'seed')]
    for kind, M, how in cells:
        t0 = time.time()
        if how == 'small':
            n, res = exact_small(kind, M)
        else:
            n, res, t = seeded(kind, M)
        row = ' / '.join(f'{res[k][0]} {res[k][1]}' for k in range(1, 5))
        print(f'   {kind} M={M:3d} ({how}): {n} / {row}   [{time.time() - t0:.0f}s]', flush=True)

# ----------------------------------------------------------------------------------------------
# --detector: phantom scores on the illustrative detector
# ----------------------------------------------------------------------------------------------

SIDE, DIST, EMIN, EMAX, HC = F(410), F(510), F(7), F(30), F(12398, 1000)


def in_band(Hk, d, x, a):
    if x == 0:
        return False
    first = HC ** 2 * Hk * d / (2 * a * x) ** 2
    order = isqrt(int(EMAX ** 2 / first)) if first <= EMAX ** 2 else 0
    while order > 0 and order * order * first > EMAX ** 2:
        order -= 1
    while (order + 1) ** 2 * first <= EMAX ** 2:
        order += 1
    return order >= 1 and order * order * first >= EMIN ** 2


def phantom_score(G, s, Lst, rels, a):
    vis = []
    for p in Lst:
        x, y, z = (dot(row, p) for row in G)
        d = s * s * dot(p, p)
        X, Y, Z = d - 2 * x * x, -2 * x * y, -2 * x * z
        if Z > 0 and 2 * DIST * max(abs(X), abs(Y)) <= SIDE * Z and in_band(height(p, 'F'), d, x, a):
            vis.append((p, d, x))
    expl = 0
    for p, d, x in vis:
        for B in rels:
            k = primitive(tuple(B[0][j] * p[0] + B[1][j] * p[1] + B[2][j] * p[2] for j in range(3)))
            if in_band(height(k, 'F'), d, x, a):
                expl += 1
                break
    return len(vis), expl


def detector(n50=30000, n100=8000):
    T1, T2, T3, T4 = TWINS
    T21 = mul(T2, T1)
    scen = [('1 twin', [T1]), ('Sigma9 pair (2 twins)', [T1, T2]), ('3 twins', [T1, T2, T3]),
            ('4 twins', TWINS), ('parent+twin, phantom sibling', [T2, T21])]
    for M, n, latt in ((50, n50, ('3.52',)), (100, n100, ('3.52', '5.43'))):
        Lst = lines(M, 'F')
        for a in latt:
            rng = random.Random(1000 + M)
            res = {name: Counter() for name, _ in scen}
            full = Counter()
            vis = Counter()
            for _ in range(n):
                q = tuple(rng.randint(-1000, 1000) for _ in range(4))
                G, s = quat_matrix(q)
                for name, rels in scen:
                    nv, ex = phantom_score(G, s, Lst, rels, F(a))
                    res[name][ex] += 1
                    full[name] += (nv > 0 and ex == nv)
                vis[nv] += 1
            print(f'   F list M={M} ({len(Lst)} lines), a={a} A, {n} random rational poses; visible lines mean '
                  f'{sum(k * v for k, v in vis.items()) / n:.2f}, max {max(vis)}')
            for name, h in res.items():
                tail = ' '.join(f'>={t}:{sum(v for k, v in h.items() if k >= t) / n:.3f}'
                                for t in range(4, 17) if any(k >= t for k in h))
                print(f'      {name:30s} mean {sum(k * v for k, v in h.items()) / n:5.2f} max {max(h):2d} '
                      f'all shown lines explained {full[name] / n:.3f}  {tail}')

# ----------------------------------------------------------------------------------------------
# --cert: per-pattern certificate (T2), numpy, floating point with outward margins
# ----------------------------------------------------------------------------------------------

def cert_experiments(trials=6):
    import numpy as np
    from math import sqrt, pi
    CUBE, MARGIN = 5.0 / 12.0, 1e-9

    def quat_to_mat(q):
        q = q / np.linalg.norm(q, axis=-1, keepdims=True)
        a, b, c, d = q[..., 0], q[..., 1], q[..., 2], q[..., 3]
        R = np.empty(q.shape[:-1] + (3, 3))
        R[..., 0, 0] = a*a+b*b-c*c-d*d; R[..., 0, 1] = 2*(b*c-a*d); R[..., 0, 2] = 2*(b*d+a*c)
        R[..., 1, 0] = 2*(b*c+a*d); R[..., 1, 1] = a*a-b*b+c*c-d*d; R[..., 1, 2] = 2*(c*d-a*b)
        R[..., 2, 0] = 2*(b*d-a*c); R[..., 2, 1] = 2*(c*d+a*b); R[..., 2, 2] = a*a-b*b-c*c+d*d
        return R

    def matched(Rs, U, Hh, chord):
        P = np.einsum('kij,hj->khi', Rs, Hh)
        D = np.abs(np.einsum('khi,mi->kmh', P, U)).max(axis=2)
        cmin = 1.0 - np.asarray(chord, float) ** 2 / 2.0
        return D >= (cmin[:, None] if np.ndim(cmin) else cmin) - MARGIN

    def search(U, Hh, eps, tau, hmin, batch=2000):
        """Every orientation (mod O) with score >= tau lies in the returned leaf boxes."""
        c = 2 * np.sin(eps / 2)
        n0 = 8
        h = CUBE / n0
        g = (np.arange(n0) + 0.5) * 2 * h - CUBE
        Pc = np.stack(np.meshgrid(g, g, g, indexing='ij'), -1).reshape(-1, 3)
        Hw = np.full(len(Pc), h)
        leaves, ev = [], 0
        off = np.array([[i, j, k] for i in (-1, 1) for j in (-1, 1) for k in (-1, 1)], float)
        while len(Pc):
            keepP, keepH = [], []
            for s0 in range(0, len(Pc), batch):
                pp, hh = Pc[s0:s0 + batch], Hw[s0:s0 + batch]
                Rs = quat_to_mat(np.concatenate([np.ones((len(pp), 1)), pp], 1))
                ub = matched(Rs, U, Hh, c + 2 * sqrt(3) * hh).sum(1)   # cell lemma
                ev += len(pp)
                alive = ub >= tau
                leaf = alive & (hh <= hmin)
                leaves += [(p0, h0, u0) for p0, h0, u0 in zip(pp[leaf], hh[leaf], ub[leaf])]
                keepP.append(pp[alive & ~leaf]); keepH.append(hh[alive & ~leaf])
            Pc, Hw = np.concatenate(keepP), np.concatenate(keepH)
            Pc = (Pc[:, None, :] + off[None] * (Hw[:, None, None] / 2)).reshape(-1, 3)
            Hw = np.repeat(Hw / 2, 8)
        return leaves, ev

    OG = []
    for perm in permutations(range(3)):
        for sg in product((1, -1), repeat=3):
            A = np.zeros((3, 3))
            for i in range(3):
                A[i, perm[i]] = sg[i]
            if np.linalg.det(A) > 0:
                OG.append(A)

    def miso(R1, R2):
        return min(np.arccos(np.clip((np.trace(R1.T @ R2 @ g) - 1) / 2, -1, 1)) for g in OG)

    # the 24 cubic rotations as unit quaternions (for vectorized misorientations)
    r2 = 1 / sqrt(2)
    QG = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    for i in range(1, 4):
        for sgn in (1, -1):
            q = [r2, 0, 0, 0]; q[i] = sgn * r2; QG.append(tuple(q))
    for i, j in ((1, 2), (1, 3), (2, 3)):
        for sgn in (1, -1):
            q = [0, 0, 0, 0]; q[i] = r2; q[j] = sgn * r2; QG.append(tuple(q))
    for sg in product((1, -1), repeat=3):
        QG.append((0.5, 0.5 * sg[0], 0.5 * sg[1], 0.5 * sg[2]))
    QG = np.array(QG)
    assert len(QG) == 24

    def qmul(a, b):
        w1, x1, y1, z1 = np.moveaxis(a, -1, 0)
        w2, x2, y2, z2 = np.moveaxis(b, -1, 0)
        return np.stack([w1*w2 - x1*x2 - y1*y2 - z1*z2, w1*x2 + x1*w2 + y1*z2 - z1*y2,
                         w1*y2 - x1*z2 + y1*w2 + z1*x2, w1*z2 + x1*y2 - y1*x2 + z1*w2], -1)

    def regions(leaves, U, Hh, eps, link=0.03):
        """Cluster leaves modulo O; per region: best sampled rotation, exact-tolerance score (lower
        bound), largest inflated score (upper bound), angular radius, matched spot set."""
        if not leaves:
            return []
        P = np.array([l[0] for l in leaves]); Hw = np.array([l[1] for l in leaves]); UB = np.array([l[2] for l in leaves])
        q = np.concatenate([np.ones((len(P), 1)), P], 1)
        q /= np.linalg.norm(q, axis=1, keepdims=True)
        Rs = quat_to_mat(q)
        M0 = matched(Rs, U, Hh, 2 * np.sin(eps / 2))
        lb = M0.sum(1)
        rad = 4 * np.arcsin(np.minimum(1.0, sqrt(3) * Hw / 2))
        qg = qmul(q[:, None, :], QG[None, :, :])          # (n, 24, 4): q_j * g

        def angles_to(i, idx):
            d = np.abs(np.einsum('ngk,k->ng', qg[idx], q[i])).max(1)
            return 2 * np.arccos(np.clip(d, -1, 1))

        assigned = -np.ones(len(P), int)
        regs = []
        for i in np.argsort(-UB):
            if assigned[i] >= 0:
                continue
            free = np.nonzero(assigned < 0)[0]
            mem = free[angles_to(i, free) <= link]
            assigned[mem] = len(regs)
            b = mem[int(np.argmax(lb[mem]))]
            regs.append(dict(best=Rs[b], lower=int(lb[b]), upper=int(UB[mem].max()),
                             radius=float((angles_to(b, mem) + rad[mem]).max()),
                             spots=set(np.nonzero(M0[b])[0].tolist())))
        return regs

    def rand_rot(rng):
        q = rng.normal(size=4)
        return quat_to_mat(q[None])[0]

    def unit_list(M):
        L = lines(M, 'F')
        H = np.array(L, float)
        return H / np.linalg.norm(H, axis=1, keepdims=True), np.array([height(h, 'F') for h in L], float)

    def visible(G, Hh, Hgt, a):
        v = Hh @ G.T
        t = np.array([1.0, 0, 0])[None] - 2 * v[:, :1] * v
        on = (t[:, 2] > 0) & (2 * 510.0 * np.maximum(abs(t[:, 0]), abs(t[:, 1])) <= 410.0 * t[:, 2])
        with np.errstate(divide='ignore'):
            E1 = 12.398 * np.sqrt(Hgt) / (2 * a * abs(v[:, 0]))
        order = np.floor(30.0 / E1)
        return v[on & (order >= 1) & (order * E1 >= 7.0)]

    def pattern(grains, M, a, kappa, nb, rng):
        Hh, Hgt = unit_list(M)
        U = []
        counts.clear()
        for G in grains:
            vis = visible(G, Hh, Hgt, a)
            counts.append(len(vis))
            for x in vis:
                if all(abs(x @ y) < 1 - 1e-12 for y in U):
                    U.append(x)
        out = []
        for x in U:
            w = rng.normal(size=3); w -= (w @ x) * x; w /= np.linalg.norm(w)
            ang = kappa * rng.uniform()
            out.append(np.cos(ang) * x + np.sin(ang) * w)
        while nb > 0:
            v = rng.normal(size=3); v /= np.linalg.norm(v)
            t = np.array([1.0, 0, 0]) - 2 * v[0] * v
            if t[2] > 0 and 2 * 510 * max(abs(t[0]), abs(t[1])) <= 410 * t[2]:
                out.append(v); nb -= 1
        return np.array(out).reshape(-1, 3), Hh

    counts = []
    TW = [np.array(B, float) / 3 for B in TWINS]
    confs = {'1 grain': lambda G, r: ([G], []), '2 random grains': lambda G, r: ([G, rand_rot(r)], []),
             '3 random grains': lambda G, r: ([G, rand_rot(r), rand_rot(r)], []),
             'parent + twin': lambda G, r: ([G, G @ TW[0]], []),
             'Sigma9 pair, parent absent': lambda G, r: ([G @ TW[0], G @ TW[1]], [G]),
             '4 twins, parent absent': lambda G, r: ([G @ T for T in TW], [G])}
    print('T2 per-pattern certificate: h_min = 2e-4 (Rodrigues), noise kappa = eps/2; Ni F list;',
          'tau = 4 for M = 50 (6 trials per cell), tau = 7 for M = 100 (3 trials per cell).')
    for M in (50, 100):
        tau = {50: 4, 100: 7}[M]
        trials = {50: 6, 100: 3}[M]
        for eps in (3e-4, 1e-3):
            for nb in (0, 3):
                for name, f in confs.items():
                    rng = np.random.default_rng(17 + M + nb + int(eps * 1e5))
                    acc = defaultdict(list)
                    for _ in range(trials):
                        grains, phantoms = f(rand_rot(rng), rng)
                        U, Hh = pattern(grains, M, 3.52, eps / 2, nb, rng)
                        t0 = time.time()
                        leaves, ev = search(U, Hh, eps, tau, 2e-4)
                        regs = regions(leaves, U, Hh, eps)
                        acc['time'].append(time.time() - t0); acc['boxes'].append(ev); acc['spots'].append(len(U))
                        # every grain with at least tau visible spots must lie in a listed region
                        found = all(any(miso(r['best'], G) <= r['radius'] for r in regs)
                                    for G, nv in zip(grains, counts) if nv >= tau)
                        acc['found'].append(found)
                        false = [r for r in regs if not any(miso(r['best'], G) <= r['radius'] for G in grains)]
                        ph = [r for r in false if any(miso(r['best'], G) <= r['radius'] for G in phantoms)]
                        acc['false'].append(len(false) - len(ph)); acc['phantom'].append(len(ph))
                        for r in ph:
                            others = set().union(*[s['spots'] for s in regs if s is not r])
                            acc['phantom_unique'].append(len(r['spots'] - others))
                            acc['phantom_score'].append(r['lower'])
                        if len(grains) == 1:
                            top = sorted(regs, key=lambda r: -r['lower'])
                            acc['certified'].append(bool(top) and top[0]['lower'] > max([tau - 1] + [r['upper'] for r in top[1:]]))
                            if top:
                                acc['radius_deg'].append(np.degrees(top[0]['radius']))
                    line = (f'   M={M:3d} eps={eps:g} spurious={nb} {name:27s} spots {np.mean(acc["spots"]):5.1f} '
                            f'time {np.mean(acc["time"]):6.2f}s boxes {np.mean(acc["boxes"]):8.0f} '
                            f'grains with >= tau spots all listed {sum(acc["found"])}/{trials} false regions {sum(acc["false"])} '
                            f'phantom regions {sum(acc["phantom"])}')
                    if acc['phantom']:
                        line += f' (scores {acc["phantom_score"]}, unique support {acc["phantom_unique"]})'
                    if acc['certified']:
                        line += (f' unique certificate {sum(acc["certified"])}/{trials}, '
                                 f'radius {np.mean(acc["radius_deg"]):.2f} deg')
                    print(line, flush=True)


if __name__ == '__main__':
    t0 = time.time()
    if '--finite' in sys.argv:
        finite_tables()
    elif '--detector' in sys.argv:
        detector()
    elif '--cert' in sys.argv:
        cert_experiments()
    else:
        check_twin_counts()
        check_domination()
        check_conic()
        check_limits()
        check_extremal()
        check_trf03()
    print('seconds:', round(time.time() - t0, 1))
