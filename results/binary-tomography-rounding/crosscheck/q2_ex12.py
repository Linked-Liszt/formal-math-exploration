"""Q2/Q3(b)/Q4 on the Example 12 grid: 51x51, S = {(3,5),(5,3),(16,15),(24,23)}.
Run:  python3 q2_ex12.py   (pure Python, exact Fractions; ~1 min)
The kernel dimension of the full line-sum map is checked separately in kernel_rank.py."""
import sys, json
from fractions import Fraction
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from bra_lib import *
from thm2 import theorem2

M = N = 51
S = [(3, 5), (5, 3), (16, 15), (24, 23)]
st = Setup(M, N, S)
print("== Theorem 2 hypotheses:", theorem2(M, N, S))
printed = {(48, 46): 1, (45, 41): -1, (43, 43): -1, (40, 38): 1, (32, 31): -1, (29, 26): 1, (27, 28): 1,
           (24, 23): -2, (21, 18): 1, (19, 20): 1, (16, 15): -1, (8, 8): 1, (5, 3): -1, (3, 5): -1, (0, 0): 1}
print("F_S equals printed polynomial:", st.F == printed)
print("h,k =", st.h, st.k, " |E| =", len(st.E), " lambda0 =", st.lam0, st.F[st.lam0],
      " lambda_delta =", st.lamd, st.F[st.lamd], " |H| =", len(st.H))
print("all g_u are ghosts inside the grid:", all(is_ghost(g, M, N, S) for g in st.G))

# coverage: pixel -> list of (u, lambda_i)
cov = {}
for u in st.E:
    for lam, c in st.F.items():
        p = (lam[0] + u[0], lam[1] + u[1])
        cov.setdefault(p, []).append((u, lam, c))
iso0 = all(len(cov[(st.lam0[0] + u[0], st.lam0[1] + u[1])]) == 1 for u in st.E)
isod = all(len(cov[(st.lamd[0] + u[0], st.lamd[1] + u[1])]) == 1 for u in st.E)
print("lambda0+E covered by a single translate (printed Lemma 10, lambda0 part):", iso0)
print("lambda_delta+E covered by a single translate (erratum Lemma 1):", isod)
multi = {p: v for p, v in cov.items() if len(v) > 1}
print("#pixels of H covered by >1 translate:", len(multi), "e.g.",
      sorted(multi.items())[:2])

# Gram matrix of {g_u}
off = [(st.E[a], st.E[b], st.gram[a][b]) for a in range(15) for b in range(15) if a < b and st.gram[a][b] != 0]
print("diag of Gram:", sorted(set(st.gram[a][a] for a in range(15))))
print("#nonzero off-diagonal Gram entries (a<b):", len(off), " e.g.", off[:6])
# independence of the g_u: exact rank of the 15 x |H| matrix
print("rank of {g_u}:", rank_fraction([[g.get(p, 0) for p in st.Hlist] for g in st.G]))

# alpha*_u = - sum_p C[u][p] x(p): exact range over binary images
print("\n== exact range of alpha*_u over ALL binary images (linear in x, optimum at x = 1{c<0} or 1{c>0})")
rng = []
for ui, u in enumerate(st.E):
    row = st.C[ui]
    amax = -sum(c for c in row if c < 0)
    amin = -sum(c for c in row if c > 0)
    rng.append((u, amin, amax))
    print(f"  u={u}: min alpha* = {amin} (~{float(amin):.4f}),  max alpha* = {amax} (~{float(amax):.4f})")
gmax = max(max(-a, b) for u, a, b in rng)
print("max |alpha*_u| over binary images and u:", gmax, "~", float(gmax),
      "| exceeds 4/9:", gmax > Fraction(4, 9), "| >= 1/2:", gmax >= Fraction(1, 2))
json.dump([(list(u), str(a), str(b)) for u, a, b in rng], open("ex12_alpha_range.json", "w"))
