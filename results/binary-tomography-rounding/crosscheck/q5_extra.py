"""Q5 extras.
 (a) random exact trials on the Example 12 grid (how often plain rounding / BRA printed / BRA erratum fail);
 (b) explicit image on the Example 12 grid with an entry of x* equal to 1/2 (Remark 15);
 (c) Fig. 2 data (M=26, N=28, S={(5,6),(7,5),(3,-2),(9,13)}): M-h, N-k, isolation of lambda0+E, lambda_delta+E;
 (d) Section 5.3 direction set on 512x512: Theorem 2 hypotheses, overlap of translates, exact range of alpha*_u.
Run: python3 q5_extra.py"""
import sys, random
from fractions import Fraction
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from bra_lib import *
from thm2 import theorem2

# (a)
M = N = 51
S = [(3, 5), (5, 3), (16, 15), (24, 23)]
st = Setup(M, N, S)
random.seed(12345)
cnt = dict(trials=0, plain=0, thm13=0, bra_p=0, bra_e=0)
for t in range(400):
    dens = random.choice([0.1, 0.3, 0.5, 0.7, 0.9])
    W = {p: 1 for p in st.Hlist if random.random() < dens}   # pixels outside H: x* = x, irrelevant
    xs, al = st.central(W)
    cnt["trials"] += 1
    if any(rnd(xs[p])[0] != W.get(p, 0) or rnd(xs[p])[1] for p in st.Hlist): cnt["plain"] += 1
    if theorem13_check(st, W, xs, al, st.lam0): cnt["thm13"] += 1
    out, _, ties = bra(st, xs, st.lam0, "bin")
    if ties or any(out[p] != W.get(p, 0) for p in st.Hlist): cnt["bra_p"] += 1
    out, _, ties = bra(st, xs, st.lamd, "bin")
    if ties or any(out[p] != W.get(p, 0) for p in st.Hlist): cnt["bra_e"] += 1
print("(a) Example 12 grid, random images on H:", cnt)
W1 = {st.lamd: 1}
xs, al = st.central(W1)
out, ah, ties = bra(st, xs, st.lamd, "bin")
print("    single pixel {(24,23)}: erratum BRA wrong pixels:",
      sorted((p, W1.get(p, 0), out[p]) for p in out if out[p] != W1.get(p, 0)))
out, ah, ties = bra(st, xs, st.lam0, "bin")
print("    single pixel {(24,23)}: printed BRA wrong pixels:",
      sorted((p, W1.get(p, 0), out[p]) for p in out if out[p] != W1.get(p, 0)))

# (b) Remark 15: pixel (5,5) is shared by g_(0,2) [as lambda=(5,3)] and g_(2,0) [as lambda=(3,5)].
# search small images supported on supp(g_(0,2)) U supp(g_(2,0)) for x*(5,5) = 1/2
a, b = st.E.index((0, 2)), st.E.index((2, 0))
supp = sorted(set(st.G[a]) | set(st.G[b]))
from itertools import combinations
hit = None
for r in range(1, 6):
    for comb in combinations(supp, r):
        W = {p: 1 for p in comb}
        xs, al = st.central(W)
        if xs[(5, 5)] == Fraction(1, 2):
            hit = W; break
    if hit: break
if hit:
    xs, al = st.central(hit)
    print("(b) image", sorted(hit), "has x*(5,5) =", xs[(5, 5)], " alpha* =",
          {u: str(v) for u, v in zip(st.E, al) if v})
    out, ah, ties = bra(st, xs, st.lam0, "bin")
    print("    printed BRA on it: ties at", ties, " wrong:", sorted(p for p in out if out[p] != hit.get(p, 0)))

# (c) Fig. 2 data
M2, N2, S2 = 26, 28, [(5, 6), (7, 5), (3, -2), (9, 13)]
print("(c) Fig. 2 Theorem 2 check:", theorem2(M2, N2, S2))
st2 = Setup(M2, N2, S2)
cov = {}
for u in st2.E:
    for lam in st2.F:
        cov.setdefault((lam[0] + u[0], lam[1] + u[1]), []).append((u, lam))
print("    F_S =", sorted(st2.F.items()))
print("    |E| =", len(st2.E), " lambda0 =", st2.lam0, " lambda_delta =", st2.lamd)
print("    lambda0+E isolated:", all(len(cov[(st2.lam0[0] + u[0], st2.lam0[1] + u[1])]) == 1 for u in st2.E),
      " lambda_delta+E isolated:", all(len(cov[(st2.lamd[0] + u[0], st2.lamd[1] + u[1])]) == 1 for u in st2.E))
print("    lambda0+E overlaps:", [(p, cov[p]) for p in sorted(cov) if any(l == st2.lam0 for _, l in cov[p]) and len(cov[p]) > 1])
for MM, NN in ((27, 29),):
    st3 = Setup(MM, NN, S2)
    cov3 = {}
    for u in st3.E:
        for lam in st3.F:
            cov3.setdefault((lam[0] + u[0], lam[1] + u[1]), []).append((u, lam))
    print(f"    on {MM}x{NN}: |E|={len(st3.E)}, lambda0+E isolated:",
          all(len(cov3[(st3.lam0[0] + u[0], st3.lam0[1] + u[1])]) == 1 for u in st3.E),
          " lambda_delta+E isolated:",
          all(len(cov3[(st3.lamd[0] + u[0], st3.lamd[1] + u[1])]) == 1 for u in st3.E),
          " Theorem 2:", theorem2(MM, NN, S2)["ok"])
