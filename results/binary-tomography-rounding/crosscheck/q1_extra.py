"""Q1 extras: p_S ordering in Section 5.2, and plain rounding with {0,1}-threshold instead of integer rounding."""
import sys
from fractions import Fraction
from itertools import product as iproduct
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from bra_lib import *
M = N = 5
S = [(1, 0), (1, 2), (0, 1), (2, 1)]
st = Setup(M, N, S)
X = [[0, 1, 1, 1, 1], [0, 1, 1, 1, 1], [0, 0, 1, 1, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]
img = {(c, r): 1 for r in range(5) for c in range(5) if X[r][c]}
ls = line_sums(img, M, N, S)
for d in S:
    ts = sorted(t for (dd, t) in ls if dd == d)
    print(d, "t asc", ts[0], "..", ts[-1], ":", [ls[(d, t)] for t in ts])
Fp = sorted(st.F)
ni = nb = 0
for bits in iproduct((0, 1), repeat=15):
    im = {p: 1 for p, b in zip(Fp, bits) if b}
    xs, al = st.central(im)
    if any(rnd(xs[p])[0] != im.get(p, 0) for p in Fp): ni += 1
    if any(binround(xs[p])[0] != im.get(p, 0) for p in Fp): nb += 1
print("plain rounding failures among 2^15 patterns: integer-rounding", ni, " {0,1}-threshold", nb)
