"""Q1 (and the 5x5 parts of Q3, Q4): Section 5.2 grid, 5x5, S = {(1,0),(1,2),(0,1),(2,1)}.
Run:  python3 q1_5x5.py      (pure Python, exact Fractions)"""
import sys
from fractions import Fraction
from itertools import product as iproduct
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from bra_lib import *
from thm2 import theorem2

M = N = 5
S = [(1, 0), (1, 2), (0, 1), (2, 1)]
st = Setup(M, N, S)

print("== Theorem 2 hypotheses (u1,u2,u3,u4) =", S)
print(theorem2(M, N, S))

# --- F_S vs printed polynomial (Section 5.2)
printed = {(4, 4): 1, (4, 3): -1, (3, 4): -1, (3, 3): 1, (3, 2): -1, (3, 1): 1, (2, 3): -1, (2, 2): 2,
           (2, 1): -1, (1, 3): 1, (1, 2): -1, (1, 1): 1, (1, 0): -1, (0, 1): -1, (0, 0): 1}
print("F_S equals printed polynomial:", st.F == printed, "| #pixels", len(st.F))
print("h,k =", st.h, st.k, " E =", st.E, " lambda0 =", st.lam0, " lambda_delta =", st.lamd,
      "weight", st.F[st.lamd])

# --- kernel of the line-sum map: exact rank over Q
pix = pixels(M, N)
lines = sorted({((a, b), a * j - b * i) for (a, b) in S for (i, j) in pix})
rows = [[1 if a * j - b * i == t else 0 for (i, j) in pix] for ((a, b), t) in lines]
r = rank_fraction(rows)
print("#lines (rows of A) =", len(rows), " rank_Q(A) =", r, " nullity =", len(pix) - r)
print("g_0 = F_S is a ghost (zero line sums, inside grid):", is_ghost(st.F, M, N, S))
print("Gram <g,g> =", st.gram)

# --- paper's image (matrix rows = eta, columns = xi)
X = [[0, 1, 1, 1, 1], [0, 1, 1, 1, 1], [0, 0, 1, 1, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]
img = {(c, rr): 1 for rr in range(5) for c in range(5) if X[rr][c]}
ls = line_sums(img, M, N, S)
def seq(d, rev=False):
    ts = sorted(t for (dd, t) in ls if dd == d)
    if rev: ts = ts[::-1]
    return [ls[(d, t)] for t in ts]
pS = [2, 3, 3, 2, 0, 1, 1, 2, 2, 1, 2, 1, 0, 0, 0, 0, 0, 0, 4, 4, 2, 0, 0, 1, 1, 1, 1, 2, 1, 2, 1, 0, 0, 0, 0, 0]
mine = seq((0, 1)) + seq((2, 1)) + seq((1, 0)) + seq((1, 2))
# direction (0,1): lines x = -t (vertical), t ascending = right-to-left; (1,0): lines y = t (horizontal)
print("paper p_S reproduced (order (0,1),(2,1),(1,0),(1,2), each by ascending t):", mine == pS)

xs, al = st.central(img)
print("paper image: alpha* =", al, " x*(lambda_delta) =", xs[st.lamd])
print("x* (rows eta=0..4):")
for j in range(5):
    print("   ", [str(xs[(i, j)]) for i in range(5)])
print("   floats:", [[round(float(xs[(i, j)]), 4) for i in range(5)] for j in range(5)])

# CGLS, 2 iterations from x0=0 (float), to compare with printed x*_2
def cgls(rows, b, iters):
    n = len(rows[0]); m = len(rows)
    x = [0.0] * n
    r = list(map(float, b))
    s = [sum(rows[i][j] * r[i] for i in range(m)) for j in range(n)]
    p = s[:]
    gam = sum(v * v for v in s)
    for _ in range(iters):
        q = [sum(rows[i][j] * p[j] for j in range(n)) for i in range(m)]
        a = gam / sum(v * v for v in q)
        x = [xi + a * pi for xi, pi in zip(x, p)]
        r = [ri - a * qi for ri, qi in zip(r, q)]
        s = [sum(rows[i][j] * r[i] for i in range(m)) for j in range(n)]
        g2 = sum(v * v for v in s)
        p = [si + (g2 / gam) * pi for si, pi in zip(s, p)]
        gam = g2
    return x
b = [ls[(d, t)] for (d, t) in lines]
x2 = cgls(rows, b, 2)
pidx = {p: n for n, p in enumerate(pix)}
print("CGLS 2 iterations (rows eta):")
for j in range(5):
    print("   ", [round(x2[pidx[(i, j)]], 4) for i in range(5)])

# --- exhaustive check: x* differs from x only on supp(F_S) (E = {(0,0)}), so it suffices to
# enumerate the 2^15 restrictions of x to supp(F_S); pixels off supp(F_S) have x* = x.
Fp = sorted(st.F)
cnt = dict(total=0, plain_fail=0, thm13_printed_fail=0, thm13_errat_fail=0, thm13_errat_halved_fail=0,
           bra_printed_fail=0, bra_errat_fail_int=0, bra_errat_fail_bin=0, bound13_fail=0, ties=0)
amax = Fraction(0)
first = {}
for bits in iproduct((0, 1), repeat=len(Fp)):
    im = {p: 1 for p, bb in zip(Fp, bits) if bb}
    xs, al = st.central(im)
    cnt["total"] += 1
    a = al[0]
    amax = max(amax, abs(a))
    if abs(a) > Fraction(4, 9): cnt["bound13_fail"] += 1
    # Corollary 16 / Section 5.2 claim: plain rounding of x*
    bad = [p for p in Fp if rnd(xs[p])[0] != im.get(p, 0) or rnd(xs[p])[1]]
    if bad:
        cnt["plain_fail"] += 1
        first.setdefault("plain", (bits, a, bad))
    if theorem13_check(st, im, xs, al, st.lam0):
        cnt["thm13_printed_fail"] += 1
    if theorem13_check(st, im, xs, al, st.lamd):
        cnt["thm13_errat_fail"] += 1
        first.setdefault("errat", (bits, a))
    # charitable erratum reading: alpha = (x*(ld+u)-round)/weight(ld)
    p = st.lamd; rr, t = rnd(xs[p])
    if t or (xs[p] - rr) / st.F[p] != a:
        cnt["thm13_errat_halved_fail"] += 1
        first.setdefault("errat_halved", (bits, a))
    out, ah, ties = bra(st, xs, st.lam0, "int")
    if ties: cnt["ties"] += 1
    if any(out[q] != im.get(q, 0) for q in out): cnt["bra_printed_fail"] += 1
    out, ah, ties = bra(st, xs, st.lamd, "int")
    if any(out[q] != im.get(q, 0) for q in out) or ties:
        cnt["bra_errat_fail_int"] += 1; first.setdefault("bra_errat", (bits, a, ah))
    out, ah, ties = bra(st, xs, st.lamd, "bin")
    if any(out[q] != im.get(q, 0) for q in out) or ties: cnt["bra_errat_fail_bin"] += 1
print("exhaustive over 2^15 patterns on supp(F_S):", cnt, " max|alpha*| =", amax)
for k, v in first.items():
    print("first failure", k, v)

# --- explicit witness for Q1/Q4
W = {(2, 2): 1, (0, 0): 1, (1, 1): 1, (3, 3): 1}   # lambda_delta + three pixels of I+
xs, al = st.central(W)
print("\nWITNESS W =", sorted(W), " alpha* =", al)
print("  A x* = A x:", all(sum(xs[q] for q in pix if a * q[1] - b * q[0] == t) == line_sums(W, M, N, S)[((a, b), t)]
                         for ((a, b), t) in lines))
print("  x* orthogonal to kernel:", dot({p: v for p, v in xs.items()}, st.F) == 0)
for p in Fp:
    if xs[p] != W.get(p, 0):
        print("   pixel", p, "w(F_S)=", st.F[p], " x =", W.get(p, 0), " x* =", xs[p], " round =", rnd(xs[p]))
print("  Theorem 13 printed (lambda0):", theorem13_check(st, W, xs, al, st.lam0) or "holds")
print("  Theorem 13 erratum (lambda_delta):", theorem13_check(st, W, xs, al, st.lamd))
for anchor, name in ((st.lam0, "printed"), (st.lamd, "erratum")):
    for mode in ("int", "bin"):
        out, ah, ties = bra(st, xs, anchor, mode)
        wrong = sorted((q, W.get(q, 0), out[q]) for q in out if out[q] != W.get(q, 0))
        print(f"  BRA {name}/{mode}: alpha_hat={ah} ties={ties} wrong (pixel,true,out)={wrong}")
# single pixel image for erratum-version Theorem 13
W1 = {(2, 2): 1}
xs, al = st.central(W1)
print("\nW1 = {(2,2)}: alpha* =", al, " x*(ld) =", xs[(2, 2)],
      " erratum RHS =", xs[(2, 2)] - rnd(xs[(2, 2)])[0])
