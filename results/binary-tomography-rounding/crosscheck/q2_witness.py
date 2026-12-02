"""Explicit witness on the Example 12 grid (51x51, S={(3,5),(5,3),(16,15),(24,23)}) and the runs of
Theorem 13 (printed / erratum), bound (13), plain rounding (Cor. 16 reading) and BRA (printed / erratum)
on the exact central solution.  Run: python3 q2_witness.py"""
import sys
from fractions import Fraction
from math import lcm
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from bra_lib import *

M = N = 51
S = [(3, 5), (5, 3), (16, 15), (24, 23)]
st = Setup(M, N, S)
pix = pixels(M, N)
lines = sorted({((a, b), a * j - b * i) for (a, b) in S for (i, j) in pix})


def verify_central(img, xs):
    ls_x = line_sums(img, M, N, S)
    ls_s = {}
    for (a, b) in S:
        for (i, j), v in xs.items():
            key = ((a, b), a * j - b * i)
            ls_s[key] = ls_s.get(key, 0) + v
    same = all(ls_s[k] == ls_x[k] for k in ls_x)
    orth = all(dot(xs, g) == 0 for g in st.G)
    return same, orth


def report(name, W):
    xs, al = st.central(W)
    same, orth = verify_central(W, xs)
    print(f"\n=== {name}: {len(W)} pixels (value 1): {sorted(W)}")
    print("  A x* = A x exactly:", same, "| x* orthogonal to all 15 ghosts g_u:", orth)
    print("  alpha* =", {u: str(a) for u, a in zip(st.E, al) if a != 0})
    big = [(u, a) for u, a in zip(st.E, al) if abs(a) > Fraction(4, 9)]
    print("  bound (13) violated at:", [(u, str(a), float(a)) for u, a in big])
    b = theorem13_check(st, W, xs, al, st.lam0)
    print("  Theorem 13 printed (lambda0+u) fails at:",
          [(u, str(a), "x*=" + str(v), "round=" + str(r), "tie" if t else "") for u, a, v, r, t in b])
    b = theorem13_check(st, W, xs, al, st.lamd)
    print("  Theorem 13 erratum (lambda_delta+u) fails at", len(b), "of 15 u; e.g.",
          [(u, str(a), "x*=" + str(v), "RHS=" + str(v - r)) for u, a, v, r, t in b[:3]])
    wr = sorted((p, W.get(p, 0), rnd(xs[p])[0], str(xs[p])) for p in pix if rnd(xs[p])[0] != W.get(p, 0) or rnd(xs[p])[1])
    wb = sorted(p for p in pix if binround(xs[p])[0] != W.get(p, 0) or binround(xs[p])[1])
    print("  plain rounding of x*: wrong pixels (pixel, true, round, x*):", wr, "| {0,1}-threshold wrong:", wb)
    for anchor, nm in ((st.lam0, "printed"), (st.lamd, "erratum")):
        for mode in ("int", "bin"):
            out, ah, ties = bra(st, xs, anchor, mode)
            wrong = sorted((q, W.get(q, 0), out[q]) for q in out if out[q] != W.get(q, 0))
            print(f"  BRA {nm}/{mode}: ties={ties}  #wrong={len(wrong)}  wrong(pixel,true,out)={wrong}")
    return xs, al


# maximiser of alpha*_u for u=(0,2): x = 1 exactly where the coefficient of x in alpha*_u is positive
ui = st.E.index((0, 2))
row = st.C[ui]                      # alpha*_u = - sum_p row[p] x(p)
Wmax = {p: 1 for p, c in zip(st.Hlist, row) if c < 0}
report("W_max (maximises alpha*_(0,2))", Wmax)

# a sparser witness: drop pixels with the smallest |coefficient| while alpha*_(0,2) stays > 1/2
order = sorted(Wmax, key=lambda p: -row[st.Hlist.index(p)])  # least negative coefficient first
W = dict(Wmax)
for p in order:
    Wt = dict(W); del Wt[p]
    a = -sum(row[st.Hlist.index(q)] for q in Wt)
    if a > Fraction(1, 2):
        W = Wt
report("W_small (greedy subset with alpha*_(0,2) > 1/2)", W)

# Single-pixel image for the erratum version
W1 = {st.lamd: 1}
xs, al = st.central(W1)
print("\nW1 = {lambda_delta=(24,23)}: alpha*_(0,0) =", al[0], " x*(lambda_delta) =", xs[st.lamd],
      " erratum RHS =", xs[st.lamd] - rnd(xs[st.lamd])[0])

# Remark 15: can an entry of x* equal exactly 1/2?  x*(p) = x(p) - sum_q R(p,q) x(q), R = K Gram^-1 K^T.
print("\n== Remark 15 check (exact subset-sum DP over all binary images): can x*(p) = 1/2 ?")
Rcol = {}
for a_i, ga in enumerate(st.G):
    for b_i, gb in enumerate(st.G):
        # Gram^{-1}[a][b] needed; recover from C = Gram^{-1} K^T
        pass
# get Gram^{-1} exactly
Ginv = solve_fraction(st.gram, [[1 if i == j else 0 for j in range(15)] for i in range(15)])
den = lcm(*[x.denominator for r in Ginv for x in r])
found = []
for p in st.Hlist:
    R = {}
    for a_i, ga in enumerate(st.G):
        if p not in ga: continue
        for b_i, gb in enumerate(st.G):
            if Ginv[a_i][b_i] == 0: continue
            for q, c in gb.items():
                R[q] = R.get(q, 0) + ga[p] * Ginv[a_i][b_i] * c
    R = {q: v for q, v in R.items() if v != 0}
    # x*(p) = x(p) - sum_q R[q] x(q). DP over achievable values of sum_{q != p} R[q] x(q)
    others = [int(R[q] * den) for q in R if q != p]
    reach = {0}
    for v in others:
        reach |= {r + v for r in reach}
    for xp in (0, 1):
        need = Fraction(xp) - Fraction(1, 2) - xp * R.get(p, 0)   # sum_{q!=p} R x = xp - 1/2 - xp R[p]
        if (need * den).denominator == 1 and int(need * den) in reach:
            found.append((p, xp))
print("  pixels/values where x* = 1/2 is attainable:", found if found else "none")
