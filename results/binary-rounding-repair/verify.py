#!/usr/bin/env python3
"""Standalone exact checks for results/binary-rounding-repair (two-pixel triangular decoding).

Run from the repository root:   lean/capped.sh -m 8G python3 results/binary-rounding-repair/verify.py
Standard library only; exact rational arithmetic (fractions.Fraction) for everything relied on; rank lower bounds
over GF(2) or modulo a prime (a lower bound for the rational rank; the |E| independent translates give the upper bound).
Expected runtime: about 2 minutes (112 s on 2026-11-29); memory well under 1 GB.

Conventions (Dulio-Pagani 2019, Ascolese-Dulio-Pagani 2024): pixel (xi, eta), 0 <= xi < M, 0 <= eta < N; a direction
(a,b) has a >= 0; its lines are a*eta - b*xi = t.  F_S = prod f_(a,b), f = x^a y^b - 1 (b >= 0), f = x^a - y^(-b) (b < 0).
h = sum a, k = sum |b|; E = [0, M-h) x [0, N-k) in lexicographic order; g_u = x^u F_S.
Decoder (variant B, the one in Lean): for u in order, P = y(p_u) - sum_{v<u} a_v g_v(p_u), Q likewise at q_u,
Z = round(Q - m s P), b = Z mod 2, a_u = (Q - b)/m; image = round(y - sum a_u g_u).  p_u = lexmin + u, q_u = double + u.
Sections:  A. the four required grids;  B. random direction sets (condition <=> private double pixel; decoding);
C. the counterexample to necessity in Theorem 2 of the 2024 paper;  D. noise thresholds;  E. minimum-norm suprema.
"""
import sys, time, random, math
from math import gcd
from fractions import Fraction as Fr
from itertools import combinations, permutations, product

T0 = time.time()
OK = True


def check(cond, msg):
    global OK
    print(('   ok   ' if cond else '   FAIL ') + msg)
    OK &= bool(cond)




def ghost(S):
    g = {(0, 0): 1}
    for a, b in S:
        if b >= 0:
            terms = [((a, b), 1), ((0, 0), -1)]
        else:
            terms = [((a, 0), 1), ((0, -b), -1)]
        new = {}
        for (x, y), c in g.items():
            for (dx, dy), c2 in terms:
                key = (x + dx, y + dy)
                new[key] = new.get(key, 0) + c * c2
        g = {p: v for p, v in new.items() if v}
    return g


def hk(S):
    return sum(a for a, _ in S), sum(abs(b) for _, b in S)


def region(S, M, N):
    h, k = hk(S)
    return [(i, j) for i in range(M - h) for j in range(N - k)]   # lexicographic order


def translates(S, M, N):
    F = ghost(S)
    E = region(S, M, N)
    return F, E, {u: {(x + u[0], y + u[1]): v for (x, y), v in F.items()} for u in E}


def usum(A):
    return (sum(a for a, _ in A), sum(b for _, b in A))


def is_simple_even_cycle(S):
    """returns (I, J) if S is a simple cycle (Definition 1 of the 2024 paper) of even size, else None."""
    S = list(S)
    parts = []
    for r in range(len(S) + 1):
        for A in combinations(range(len(S)), r):
            B = [i for i in range(len(S)) if i not in A]
            if usum([S[i] for i in A]) == usum([S[i] for i in B]):
                parts.append((A, tuple(B)))
    if len(parts) != 2:       # (I,J) and (J,I)
        return None
    for r in range(1, len(S)):
        for T in combinations(range(len(S)), r):
            for r2 in range(1, len(T)):
                for A in combinations(T, r2):
                    B = [i for i in T if i not in A]
                    if usum([S[i] for i in A]) == usum([S[i] for i in B]):
                        return None
    if len(S) % 2:
        return None
    I, J = parts[0]
    return [S[i] for i in I], [S[i] for i in J]


def D2024(I, J):
    D = set()
    for r in range(len(I) + 1):
        for Ip in combinations(I, r):
            for s in range(len(J) + 1):
                for Jp in combinations(J, s):
                    w = (usum(Ip)[0] - usum(Jp)[0], usum(Ip)[1] - usum(Jp)[1])
                    D.add(w)
                    D.add((-w[0], -w[1]))
    return D


def uniqueness2024(S, M, N):
    """Theorem 2 of the 2024 paper, with w = 0 excluded."""
    IJ = is_simple_even_cycle(S)
    if IJ is None:
        return None
    h, k = hk(S)
    if not (h < M and k < N):
        return None
    D = D2024(*IJ)
    return all(abs(w[0]) >= M - h or abs(w[1]) >= N - k for w in D if w != (0, 0))


def uniqueness2019(S, M, N):
    """Theorem 2 of the 2019 paper (conditions (5)-(8)); S = [u1,u2,u3,u4] with u4 = u1+u2+-u3."""
    u1, u2, u3, u4 = S
    if (u1[0] + u2[0] + u3[0], u1[1] + u2[1] + u3[1]) != u4 and (u1[0] + u2[0] - u3[0], u1[1] + u2[1] - u3[1]) != u4:
        return None
    h, k = hk(S)
    if not (h < M and k < N):
        return None
    hat = [(u1[0] - u4[0], u1[1] - u4[1]), (u2[0] - u4[0], u2[1] - u4[1]), (u1[0] + u2[0], u1[1] + u2[1])]
    D = {(s * a, s * b) for a, b in list(S) + hat for s in (1, -1)}
    mn = min(M - h, N - k)
    A_ = [w for w in D if abs(w[0]) > abs(w[1]) or (abs(w[0]) == abs(w[1]) and mn == M - h)]
    B_ = [w for w in D if w not in A_]
    c5 = (not A_) or min(abs(a) for a, _ in A_) >= mn
    c6 = (not B_) or min(abs(b) for _, b in B_) >= mn
    c7 = not (M - h < N - k) or all(abs(a) >= M - h or abs(b) >= N - k for a, b in B_)
    c8 = not (N - k < M - h) or all(abs(a) >= M - h or abs(b) >= N - k for a, b in A_)
    return c5 and c6 and c7 and c8


def lines(S, M, N):
    L = {}
    for d, (a, b) in enumerate(S):
        for x in range(M):
            for y in range(N):
                L.setdefault((d, a * y - b * x), []).append((x, y))
    return L


def rank_gf2(S, M, N):
    """rank over GF(2) of the line-incidence matrix: a lower bound for the rank over Q."""
    idx = {(x, y): x * N + y for x in range(M) for y in range(N)}
    rows = [sum(1 << idx[p] for p in pts) for pts in lines(S, M, N).values()]
    basis = {}   # pivot bit -> row
    for r in rows:
        while r:
            top = r.bit_length() - 1
            if top in basis:
                r ^= basis[top]
            else:
                basis[top] = r
                break
    return len(basis)


def rank_modp(S, M, N, P=1000003):
    """rank modulo a prime (lower bound for the rank over Q); sparse dict rows."""
    idx = {(x, y): x * N + y for x in range(M) for y in range(N)}
    rows = [{idx[p]: 1 for p in pts} for pts in lines(S, M, N).values()]
    basis = {}
    for r in rows:
        r = dict(r)
        while r:
            top = max(r)
            if top in basis:
                b = basis[top]
                f = r[top] * pow(b[top], -1, P) % P
                for c, v in b.items():
                    nv = (r.get(c, 0) - f * v) % P
                    if nv:
                        r[c] = nv
                    else:
                        r.pop(c, None)
            else:
                basis[top] = r
                break
    return len(basis)


def lexmin(F):
    return min(F)


def double_point(F):
    d = [p for p, v in F.items() if abs(v) == 2]
    return d


def certificate(S, M, N):
    """choose p_u = lexmin + u, q_u = double + u; check the hypotheses of the decoding theorem.
    Returns dict with the data and the checks."""
    F, E, G = translates(S, M, N)
    lam = lexmin(F)
    dp = double_point(F)
    assert len(dp) == 1, dp
    dl = dp[0]
    p = {u: (lam[0] + u[0], lam[1] + u[1]) for u in E}
    q = {u: (dl[0] + u[0], dl[1] + u[1]) for u in E}
    order = list(E)   # lexicographic
    pos = {u: i for i, u in enumerate(order)}
    unit = all(G[u][p[u]] in (1, -1) for u in E)
    dbl = all(G[u][q[u]] in (2, -2) for u in E)
    p_tri = all(p[u] not in G[v] for u in E for v in E if pos[v] > pos[u])
    q_tri = all(q[u] not in G[v] for u in E for v in E if pos[v] > pos[u])
    q_priv = all(q[u] not in G[v] for u in E for v in E if v != u)
    p_priv = all(p[u] not in G[v] for u in E for v in E if v != u)
    return dict(F=F, E=E, G=G, p=p, q=q, order=order, unit=unit, dbl=dbl, p_tri=p_tri, q_tri=q_tri,
                q_priv=q_priv, p_priv=p_priv)


def decode(cert, y, variant='B'):
    """exact two-pixel triangular decoder.  y: dict pixel -> Fraction (pixels outside the ghost region may be absent;
    they are returned unchanged).  variant 'A': a_u = s (P - x_p) (the coordinator's rule); 'B': a_u = (Q - x_q)/m.
    Returns (coefficients, image on the ghost region) or raises if a Z value is not one of the four admissible values."""
    G, p, q, order = cert['G'], cert['p'], cert['q'], cert['order']
    a = {}
    for i, u in enumerate(order):
        s = G[u][p[u]]
        m = G[u][q[u]]
        P = y.get(p[u], 0) - sum(a[v] * G[v].get(p[u], 0) for v in order[:i])
        Q = y.get(q[u], 0) - sum(a[v] * G[v].get(q[u], 0) for v in order[:i])
        r = m * s
        Z = Q - r * P
        if Z.denominator != 1:
            raise ValueError('Z not an integer', u, Z)
        Z = int(Z)
        xq = Z % 2
        xp, rem = divmod(xq - Z, r)
        if rem or xp not in (0, 1):
            raise ValueError('Z outside the admissible set', u, Z)
        a[u] = s * (P - xp) if variant == 'A' else (Q - xq) / m
    H = set().union(*[set(G[u]) for u in order]) if order else set()
    img = {z: y.get(z, 0) - sum(a[u] * G[u].get(z, 0) for u in order) for z in H}
    return a, img


def gram(cert):
    G, E = cert['G'], cert['order']
    return [[Fr(sum(G[u].get(z, 0) * v for z, v in G[w].items())) for w in E] for u in E]


def inverse(A):
    n = len(A)
    Am = [list(row) + [Fr(int(i == j)) for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        piv = next(i for i in range(c, n) if Am[i][c] != 0)
        Am[c], Am[piv] = Am[piv], Am[c]
        inv = 1 / Am[c][c]
        Am[c] = [v * inv for v in Am[c]]
        for i in range(n):
            if i != c and Am[i][c] != 0:
                f = Am[i][c]
                Am[i] = [s - f * v for s, v in zip(Am[i], Am[c])]
    return [row[n:] for row in Am]


def minnorm_coeffs(cert, Ginv, x):
    """alpha* = -G^{-1} c,  c_v = <g_v, x>."""
    E, G = cert['order'], cert['G']
    c = [sum(v * x.get(z, 0) for z, v in G[u].items()) for u in E]
    n = len(E)
    return {E[i]: -sum(Ginv[i][j] * c[j] for j in range(n)) for i in range(n)}


def synth(cert, x, a):
    G, E = cert['G'], cert['order']
    H = set().union(*[set(G[u]) for u in E])
    y = {z: Fr(x.get(z, 0)) for z in set(x) | H}
    for u in E:
        for z, v in G[u].items():
            y[z] += a[u] * v
    return y


def binary_ghosts(cert, limit=5, max_nodes=10**7):
    """exhaustive search for nonzero {-1,0,1}-valued vectors in span{g_u} (= all ghosts when the kernel is the span).
    Uses the triangular pixels p_u (lexmin + u): d(p_u) = s c_u + sum_{v<u} c_v g_v(p_u) in {-1,0,1}.
    Returns (list of found coefficient vectors, complete flag)."""
    G, p, order = cert['G'], cert['p'], cert['order']
    n = len(order)
    pos = {u: i for i, u in enumerate(order)}
    H = set().union(*[set(G[u]) for u in order])
    last = {z: max(pos[u] for u in order if z in G[u]) for z in H}   # a pixel is final once its last translate is set
    final_at = [[] for _ in range(n)]
    for z, i in last.items():
        final_at[i].append(z)
    found = []
    nodes = 0
    c = [0] * n                    # integer: d(p_u) integer and g integer force integer coefficients
    d = {z: 0 for z in H}

    def rec(i):
        nonlocal nodes
        if len(found) >= limit or nodes > max_nodes:
            return
        nodes += 1
        if i == n:
            if any(c):
                found.append(list(c))
            return
        u = order[i]
        s = G[u][p[u]]
        base = d[p[u]]           # contributions of earlier translates at p_u
        for t in (-1, 0, 1):
            cu = s * (t - base)
            c[i] = cu
            if cu:
                for z, v in G[u].items():
                    d[z] += cu * v
            if all(abs(d[z]) <= 1 for z in final_at[i]):
                rec(i + 1)
            if cu:
                for z, v in G[u].items():
                    d[z] -= cu * v
            c[i] = 0
    rec(0)
    return found, nodes <= max_nodes


def binary_ghost_bruteforce(S, M, N):
    """independent check: pixels r_u = lexMAX + u are triangular in REVERSE order; every ghost is determined by its
    values there (the matrix (g_v(r_u)) is triangular with unit diagonal).  Enumerate all 3^|E| value patterns."""
    from itertools import product
    F, E, G = translates(S, M, N)
    lam = max(F)
    r = {u: (lam[0] + u[0], lam[1] + u[1]) for u in E}
    order = sorted(E, reverse=True)       # r_u is not in the support of any later (= lex smaller) translate
    assert all(r[u] not in G[v] for i, u in enumerate(order) for v in order[i + 1:])
    out = []
    for vals in product((-1, 0, 1), repeat=len(E)):
        if not any(vals):
            continue
        c = {}
        for i, u in enumerate(order):
            base = sum(c[v] * G[v].get(r[u], 0) for v in order[:i])
            c[u] = (vals[i] - base) * G[u][r[u]]
        d = {}
        for u in E:
            for z, v in G[u].items():
                d[z] = d.get(z, 0) + c[u] * v
        if all(abs(v) <= 1 for v in d.values()):
            out.append(c)
    return out




def rnd(v):
    return math.floor(v + Fr(1, 2))


def decode_noisy(cert, y):
    G, p, q, order = cert['G'], cert['p'], cert['q'], cert['order']
    a = {}
    for i, u in enumerate(order):
        s, m = G[u][p[u]], G[u][q[u]]
        P = y.get(p[u], 0) - sum(a[v] * G[v].get(p[u], 0) for v in order[:i])
        Q = y.get(q[u], 0) - sum(a[v] * G[v].get(q[u], 0) for v in order[:i])
        b = rnd(Q - m * s * P) % 2
        a[u] = (Q - b) / m
    H = set().union(*[set(G[u]) for u in order])
    return a, {z: rnd(y.get(z, 0) - sum(a[u] * G[u].get(z, 0) for u in order)) for z in H}


def thresholds(cert):
    G, p, q, order = cert['G'], cert['p'], cert['q'], cert['order']
    pos = {u: i for i, u in enumerate(order)}
    cu = {u: sum(abs(G[v].get(p[u], 0)) for v in order if pos[v] < pos[u]) for u in order}
    H = set().union(*[set(G[u]) for u in order])
    cov = {z: sum(abs(G[u].get(z, 0)) for u in order) for z in H}
    step = min(Fr(1, 6 + 2 * c) for c in cu.values())
    image = min(Fr(1, 2 + c) for c in cov.values())
    return cu, cov, step, image


def adversarial(cert, Ginv, eps, trials=200):
    """random binary images, min-norm solution, then sign noise of size eps (worst-case style): count failures."""
    G, E = cert['G'], cert['order']
    H = sorted(set().union(*[set(G[u]) for u in E]))
    fails = 0
    for _ in range(trials):
        x = {z: 1 for z in H if random.random() < .5}
        a = minnorm_coeffs(cert, Ginv, x)
        y = synth(cert, x, a)
        y = {z: v + random.choice([-1, 1]) * eps for z, v in y.items()}
        ah, img = decode_noisy(cert, y)
        if any(img[z] != x.get(z, 0) for z in H):
            fails += 1
    return fails


def sharp_pair(cert):
    """two binary images and one data vector within 1/6 of both (the universal limit), for translate 0."""
    G, E, q = cert['G'], cert['order'], cert['q']
    u = E[0]
    m = G[u][q[u]]
    c = Fr(-2, 3 * m)
    D = {z: c * v for z, v in G[u].items()}
    D[q[u]] += 1
    return max(abs(v) for v in D.values()) / 2



# ===== tests =====
random.seed(20261129)


def run_decode(cert, x, a):
    y = synth(cert, x, a)
    out = []
    for var in 'AB':
        try:
            ah, img = decode(cert, y, var)
            out.append(ah == a and all(img[z] == x.get(z, 0) for z in img))
        except ValueError:
            out.append(False)
    return all(out)


def ghost_region(cert):
    return sorted(set().union(*[set(cert['G'][u]) for u in cert['order']]))


def kernel_ok(S, M, N, nE):
    r = rank_gf2(S, M, N)
    if r != M * N - nE:
        r = rank_modp(S, M, N)
    return r == M * N - nE


print('A. The required grids: hypotheses, kernel = span of translates, exact decoding of min-norm and other solutions')
GRIDS = [('2019 Section 5.2', [(1, 0), (1, 2), (0, 1), (2, 1)], 5, 5),
         ('7 x 9 fixture', [(1, 0), (0, 1), (2, 3), (3, 4)], 7, 9),
         ('2019 Example 12', [(3, 5), (5, 3), (16, 15), (24, 23)], 51, 51),
         ('2024 Example 2 (six directions)', [(3, -1), (1, 2), (1, 3), (1, -3), (7, 3), (3, -4)], 18, 18)]
CERTS = {}
for name, S, M, N in GRIDS:
    cert = certificate(S, M, N)
    CERTS[name] = cert
    E = cert['order']
    Ginv = inverse(gram(cert))
    print(f' {name}: {M}x{N}, |E| = {len(E)}')
    check(uniqueness2024(S, M, N) and (len(S) != 4 or uniqueness2019(S, M, N)), 'uniqueness condition of the papers holds')
    check(kernel_ok(S, M, N, len(E)), 'rank of the line-sum map is MN - |E| (real solutions = x + span of translates)')
    check(cert['unit'] and cert['dbl'] and cert['p_tri'] and cert['q_tri'], 'two-pixel certificate (lexmin, double point)')
    check(cert['q_priv'], 'double pixels private')
    H = ghost_region(cert)
    n_ok = n = 0
    if len(E) == 1:
        u = E[0]
        sup = sorted(cert['G'][u])
        for mask in range(1 << len(sup)):
            x = {z: 1 for i, z in enumerate(sup) if mask >> i & 1}
            astar = minnorm_coeffs(cert, Ginv, x)
            for a in (astar, {u: astar[u] + Fr(random.randint(-10**6, 10**6), random.randint(1, 10**4))},
                      {u: Fr(random.choice([-1, 1]) * 10**9 + 1, 3)}):
                n += 1; n_ok += run_decode(cert, x, a)
        check(n_ok == n, f'all {2 ** len(sup)} patterns on the ghost support, from the min-norm and two other solutions ({n} cases)')
    else:
        for _ in range(120):
            x = {z: 1 for z in H if random.random() < random.choice([0.1, 0.5, 0.9])}
            for a in (minnorm_coeffs(cert, Ginv, x), {u: Fr(random.randint(-10**6, 10**6), random.randint(1, 10**4)) for u in E}):
                n += 1; n_ok += run_decode(cert, x, a)
        check(n_ok == n, f'{n} random images, min-norm and random real solutions')
    if name == '2019 Example 12':
        x13 = {z: 1 for z in [(2, 0), (3, 7), (5, 5), (10, 8), (16, 17), (23, 18), (24, 25), (31, 26), (32, 33), (42, 38),
                              (43, 45), (45, 43), (50, 46)]}
        a13 = minnorm_coeffs(cert, Ginv, x13)
        y13 = synth(cert, x13, a13)
        u = (0, 2)
        check(a13[u] == Fr(40, 77) and y13[cert['p'][u]] - rnd(y13[cert['p'][u]]) == Fr(-37, 77)
              and y13[cert['q'][u]] - rnd(y13[cert['q'][u]]) == Fr(-3, 77),
              "13-pixel image: alpha*_(0,2) = 40/77; Theorem 13 printed gives -37/77, erratum form -3/77")
        check(run_decode(cert, x13, a13), '13-pixel image decoded exactly from its min-norm solution')
        allok = True
        for ui, u in enumerate(E):
            coef = {z: sum(Ginv[ui][vi] * cert['G'][v].get(z, 0) for vi, v in enumerate(E)) for z in H}
            for sgn in (1, -1):
                x = {z: 1 for z, c in coef.items() if sgn * c < 0}
                allok &= run_decode(cert, x, minnorm_coeffs(cert, Ginv, x))
        check(allok, 'the 30 extremal images (largest |alpha*_u|, each sign) decode exactly')
print(f'   [{time.time() - T0:.0f}s]')


def norm(v):
    a, b = v
    return (-a, -b) if a < 0 or (a == 0 and b < 0) else (a, b)


def prim(v):
    return v != (0, 0) and gcd(abs(v[0]), abs(v[1])) == 1


def rand_dir(R):
    while True:
        v = (random.randint(0, R), random.randint(-R, R))
        if prim(v):
            return norm(v)


def rand_set(d, R):
    while True:
        if d == 4:
            u1, u2, u3 = rand_dir(R), rand_dir(R), rand_dir(R)
            sg = random.choice([1, -1])
            S = [u1, u2, u3, (u1[0] + u2[0] + sg * u3[0], u1[1] + u2[1] + sg * u3[1])]
        else:
            S = [rand_dir(R) for _ in range(d - 1)]
            i = random.choice(range(1, d))
            S = S + [(usum(S[:i])[0] - usum(S[i:])[0], usum(S[:i])[1] - usum(S[i:])[1])]
        if not all(prim(v) for v in S):
            continue
        S = [norm(v) for v in S]
        if len(set(S)) == d and is_simple_even_cycle(S) is not None:
            return S


print('B. Random direction sets (|E| <= 10): the condition of Theorem 2 versus private double pixels, true uniqueness, decoding')
tally = {}
problems = []
tB = time.time()
while time.time() - tB < 90:
    d = random.choice([4, 4, 6])
    S = rand_set(d, random.choice([3, 4, 6]) if d == 6 else random.choice([2, 3, 4, 6]))
    h, k = hk(S)
    M, N = h + random.randint(1, 5), k + random.randint(1, 5)
    if (M - h) * (N - k) > 10:
        continue
    cond = uniqueness2024(S, M, N)
    if cond is None:
        continue
    F = ghost(S)
    if len(F) != 2 ** d - 1 or len(double_point(F)) != 1:
        problems.append(('ghost structure', S, M, N)); continue
    cert = certificate(S, M, N)
    if d == 4 and uniqueness2019(S, M, N) is not None and uniqueness2019(S, M, N) != cond:
        problems.append(('2019 and 2024 conditions differ', S, M, N))
    if cond != cert['q_priv']:
        problems.append(('condition and private double pixel differ', S, M, N))
    if cond and not (cert['unit'] and cert['dbl'] and cert['p_tri']):
        problems.append(('certificate fails under the condition', S, M, N))
    gh, complete = binary_ghosts(cert, limit=1, max_nodes=200000)
    if not complete:
        continue
    truth = not gh
    key = (d, cond, truth)
    tally[key] = tally.get(key, 0) + 1
    if cond and not truth:
        problems.append(('condition holds but a binary ghost exists', S, M, N))
    if cond and random.random() < 0.2:
        Ginv = inverse(gram(cert))
        H = ghost_region(cert)
        x = {z: 1 for z in H if random.random() < .5}
        for a in (minnorm_coeffs(cert, Ginv, x), {u: Fr(random.randint(-999, 999), random.randint(1, 99)) for u in cert['order']}):
            if not run_decode(cert, x, a):
                problems.append(('decoder', S, M, N))
for key in sorted(tally):
    print(f'   (directions {key[0]}, condition {key[1]}, truly unique {key[2]}): {tally[key]} grids')
check(not problems, f'condition <=> private double pixel; condition => certificate, uniqueness and exact decoding; '
      f'2019 = 2024 condition for four directions  (problems: {problems[:3]})')
check(not any(k[0] == 4 and k[1] != k[2] for k in tally), 'four directions: condition <=> uniqueness in every sampled grid')
check(any(k == (6, False, True) for k in tally), 'six directions: grids that are uniquely determined although the condition fails')
print(f'   [{time.time() - T0:.0f}s]')

print('C. Counterexample to the "only if" of Theorem 2 (2024): S = (0,1),(2,1),(1,3),(1,0),(3,-1),(1,-6) on 9 x 14')
S, M, N = [(0, 1), (2, 1), (1, 3), (1, 0), (3, -1), (1, -6)], 9, 14
IJ = is_simple_even_cycle(S)
check(IJ is not None and sorted(IJ[0]) == [(1, 0), (3, -1)] and usum(IJ[0]) == usum(IJ[1]) == (4, -1),
      'even simple cycle, I = {(1,0),(3,-1)}, u(I) = u(J) = (4,-1)')
h, k = hk(S)
check(h == 8 and k == 12 and h < M and k < N, 'valid: h = 8 < 9, k = 12 < 14; E = 1 x 2')
bad = sorted(w for w in D2024(*IJ) if w != (0, 0) and abs(w[0]) < M - h and abs(w[1]) < N - k)
check(bad == [(0, -1), (0, 1)], f'the condition fails exactly at w = {bad}')
cert = certificate(S, M, N)
check(kernel_ok(S, M, N, 2), 'kernel of the line-sum map = span of the two translates')
gh1, complete = binary_ghosts(cert, limit=3)
gh2 = binary_ghost_bruteforce(S, M, N)
check(complete and not gh1 and not gh2, 'no nonzero {-1,0,1} ghost (two independent exhaustive searches): unique')
G = cert['G']; u0, u1 = cert['order']
f = {z: G[u0].get(z, 0) + G[u1].get(z, 0) for z in set(G[u0]) | set(G[u1])}
f2 = {z: G[u0].get(z, 0) - G[u1].get(z, 0) for z in set(G[u0]) | set(G[u1])}
check(max(map(abs, f.values())) == 2 and max(map(abs, f2.values())) == 3,
      "the paper's Lemma 1 fails: g_(0,0) + g_(0,1) has an entry 2, g_(0,0) - g_(0,1) an entry 3")
check(usum([(1, 3), (1, 0)]) == usum([(2, 1), (0, 1), (0, 1)]) == (2, 3),
      'a relation with a repeated direction, which the proof of Lemma 1 does not allow for: (1,3) + (1,0) = (2,1) + 2 (0,1)')
check(not cert['q_priv'] and not cert['q_tri'], 'double pixels not private, not triangular in lexicographic order')
noorder = True
for order in permutations(cert['E']):
    good = True
    for i, u in enumerate(order):
        later = set().union(*[set(G[v]) for v in order[i + 1:]]) if i + 1 < len(order) else set()
        T = [z for z in G[u] if z not in later]
        good &= any(abs(G[u][z]) == 2 for z in T) and any(abs(G[u][z]) == 1 for z in T)
    noorder &= not good
check(noorder, 'no ordering of the translates admits a two-pixel certificate')
print(f'   [{time.time() - T0:.0f}s]')

print('D. Noise: decoder threshold eps* = min(min_u 1/(6+2c_u), min_z 1/(2+cov z)) and the universal limit 1/6')
for name in CERTS:
    cert = CERTS[name]
    cu, cov, step, image = thresholds(cert)
    Ginv = inverse(gram(cert))
    eps = min(step, image)
    below = adversarial(cert, Ginv, eps - Fr(1, 10**6), trials=60)
    above = adversarial(cert, Ginv, Fr(1, 6) + Fr(1, 100), trials=60)
    check(eps == Fr(1, 6) and sharp_pair(cert) == Fr(1, 6) and below == 0 and above > 0,
          f'{name}: eps* = {eps}; universal-limit pair at distance {sharp_pair(cert)}; random sign noise of size eps*-1e-6: '
          f'{below}/60 failures; of size 1/6+1/100: {above}/60')
S, M, N = [(5, 6), (7, 5), (3, -2), (9, 13)], 26, 28
cert = certificate(S, M, N)
cu, cov, step, image = thresholds(cert)
check(uniqueness2019(S, M, N) and cert['q_priv'] and min(step, image) == Fr(1, 6) and sharp_pair(cert) == Fr(1, 6)
      and adversarial(cert, inverse(gram(cert)), Fr(1, 6) - Fr(1, 10**6), trials=40) == 0,
      '2019 Fig. 2 directions (5,6),(7,5),(3,-2),(9,13) on 26 x 28 (|E| = 4): eps* = 1/6, no failures just below it')
S, M, N = [(0, 1), (3, -1), (1, -1), (2, 1)], 8, 5
cert = certificate(S, M, N)
cu, cov, step, image = thresholds(cert)
check(uniqueness2019(S, M, N) and not cert['p_priv'] and cert['p_tri'] and min(step, image) == Fr(1, 8),
      'triangular case S = (0,1),(3,-1),(1,-1),(2,1) on 8 x 5: lexmin pixel of the second translate lies in the first; '
      'eps* = 1/8 with lexmin pixels')
F, E, G = translates(S, M, N)
lmax = max(F)
alt_p = {E[0]: (min(F)[0] + E[0][0], min(F)[1] + E[0][1]), E[1]: (lmax[0] + E[1][0], lmax[1] + E[1][1])}
check(all(alt_p[u] not in G[v] for u in E for v in E if v != u) and all(abs(G[u][alt_p[u]]) == 1 for u in E),
      '  ... choosing the lexmax pixel for the second translate makes both single pixels private (eps* = 1/6)')
print(f'   [{time.time() - T0:.0f}s]')

print('E. Supremum over binary images of the minimum-norm coefficient |alpha*_u| (= ||dual vector||_1 / 2)')


def sup_alpha(cert, only=None):
    E, G = cert['order'], cert['G']
    Gm = gram(cert)
    n = len(E)
    H = ghost_region(cert)
    best = (Fr(0), None)
    for ui in (range(n) if only is None else [only]):
        A = [row[:] + [Fr(int(i == ui))] for i, row in enumerate(Gm)]
        for c in range(n):
            piv = next(i for i in range(c, n) if A[i][c] != 0); A[c], A[piv] = A[piv], A[c]
            iv = 1 / A[c][c]; A[c] = [v * iv for v in A[c]]
            for i in range(n):
                if i != c and A[i][c] != 0:
                    f_ = A[i][c]; A[i] = [s - f_ * v for s, v in zip(A[i], A[c])]
        col = [A[i][n] for i in range(n)]
        dual = {z: sum(col[j] * G[E[j]].get(z, 0) for j in range(n)) for z in H}
        val = -sum(v for v in dual.values() if v < 0)
        if val > best[0]:
            best = (val, E[ui], {z for z, v in dual.items() if v < 0})
    return best


v12 = sup_alpha(CERTS['2019 Example 12'])
check(v12[0] == Fr(40, 77), f'Example 12: sup = {v12[0]} at u = {v12[1]} (2019 bound (13): 4/9)')
v2 = sup_alpha(CERTS['2024 Example 2 (six directions)'])
check(v2[0] == Fr(35961, 48316) and v2[0] > Fr(1, 2) > Fr(2 ** 5, 2 ** 6 + 2),
      f"2024 Example 2 grid (18 x 18, overlapping translates): sup = {v2[0]} ~ {float(v2[0]):.4f} > 1/2; the paper's bound (8) is 32/66")
S, M, N = [(1, 3), (1, 5), (1, 0), (3, 8)], 7, 43
cert = certificate(S, M, N)
check(uniqueness2019(S, M, N) and uniqueness2024(S, M, N) and cert['q_priv'] and cert['p_priv'],
      'four directions (1,3),(1,5),(1,0),(3,8) on 7 x 43: both papers\' uniqueness conditions hold (E = 1 x 27)')
val, u, img = sup_alpha(cert, only=cert['order'].index((0, 13)))
x = {z: 1 for z in img}
a = minnorm_coeffs(cert, inverse(gram(cert)), x)
y = synth(cert, x, a)
check(val == Fr(4610224485804, 4591906665979) and val > 1 and a[u] == val and y[cert['p'][u]] == val and x.get(cert['p'][u], 0) == 0,
      f'a {len(x)}-pixel image has alpha*_{u} = {val} ~ {float(val):.6f} > 1; the min-norm value at the private pixel '
      f'{cert["p"][u]} is > 1 where the image is 0')
check(run_decode(cert, x, a), '  ... and the two-pixel decoder recovers that image exactly')
print(f'total {time.time() - T0:.0f}s')
print('ALL OK' if OK else 'SOME CHECK FAILED')
