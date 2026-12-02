"""Remark 15 check on the Example 12 grid: construct an explicit binary image whose exact central
solution has an entry equal to 1/2, via subset-sum with backtracking.  Run: python3 q5_half.py"""
import sys
from fractions import Fraction
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from bra_lib import *

M = N = 51
S = [(3, 5), (5, 3), (16, 15), (24, 23)]
st = Setup(M, N, S)
Ginv = solve_fraction(st.gram, [[1 if i == j else 0 for j in range(15)] for i in range(15)])
p = (5, 5)
R = {}
for ai, ga in enumerate(st.G):
    if p not in ga:
        continue
    for bi, gb in enumerate(st.G):
        if Ginv[ai][bi]:
            for q, c in gb.items():
                R[q] = R.get(q, 0) + ga[p] * Ginv[ai][bi] * c
R = {q: v for q, v in R.items() if v}
print("x*(5,5) = x(5,5) - sum_q R(q) x(q), with R =", {q: str(v) for q, v in sorted(R.items())})
for xp in (1, 0):
    target = Fraction(xp) - Fraction(1, 2) - xp * R.get(p, 0)
    others = [q for q in sorted(R) if q != p]
    # backtracking subset sum (exact)
    best = None
    def rec(i, acc, chosen):
        global best
        if best is not None:
            return
        if acc == target:
            best = list(chosen); return
        if i == len(others):
            return
        rec(i + 1, acc + R[others[i]], chosen + [others[i]])
        rec(i + 1, acc, chosen)
    rec(0, Fraction(0), [])
    if best is not None:
        W = {q: 1 for q in best}
        if xp:
            W[p] = 1
        xs, al = st.central(W)
        print(f"x(5,5)={xp}: image {sorted(W)} -> x*(5,5) = {xs[p]};  alpha* =",
              {u: str(v) for u, v in zip(st.E, al) if v})
        for anchor, nm in ((st.lam0, "printed"),):
            out, ah, ties = bra(st, xs, anchor, "bin")
            print("   BRA printed: ties", ties, "wrong", sorted(q for q in out if out[q] != W.get(q, 0)))
