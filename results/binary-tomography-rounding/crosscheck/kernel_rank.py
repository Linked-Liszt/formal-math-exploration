"""Kernel dimension of the grid-model line-sum map A (lines x pixels) on an M x N grid.
rank_p(A) <= rank_Q(A) for any prime p, so rank_p(A) = MN - |E| together with |E| explicit
linearly independent ghosts proves nullity_Q(A) = |E| exactly.
Run:  uv run --with numpy python kernel_rank.py 51 51 "3,5;5,3;16,15;24,23"
      uv run --with numpy python kernel_rank.py 5 5 "1,0;1,2;0,1;2,1"
"""
import sys, time
import numpy as np

M, N = int(sys.argv[1]), int(sys.argv[2])
S = [tuple(map(int, s.split(","))) for s in sys.argv[3].split(";")]
P = 2147483629  # prime < 2^31 (checked below)


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1 if i == 2 else 2
    return True


assert is_prime(P)
pix = [(i, j) for j in range(N) for i in range(M)]
lines = sorted({((a, b), a * j - b * i) for (a, b) in S for (i, j) in pix})
lidx = {l: n for n, l in enumerate(lines)}
A = np.zeros((len(pix), len(lines)), dtype=np.int64)  # transpose: pixels x lines (same rank)
for n, (i, j) in enumerate(pix):
    for (a, b) in S:
        A[n, lidx[((a, b), a * j - b * i)]] = 1
print("pixels", len(pix), "lines", len(lines))

t0 = time.time()
R = A
rank = 0
nr, nc = R.shape
row = 0
for c in range(nc):
    if row == nr:
        break
    col = R[row:, c]
    nz = np.nonzero(col)[0]
    if nz.size == 0:
        continue
    piv = row + nz[0]
    if piv != row:
        R[[row, piv]] = R[[piv, row]]
    inv = pow(int(R[row, c]), P - 2, P)
    R[row, c:] = (R[row, c:] * inv) % P
    below = row + 1 + np.nonzero(R[row + 1:, c])[0]
    if below.size:
        f = R[below, c][:, None]
        R[np.ix_(below, np.arange(c, nc))] = (R[np.ix_(below, np.arange(c, nc))] - (f * R[row, c:][None, :]) % P) % P
    row += 1
rank = row
print(f"rank mod {P} = {rank};  MN - rank = {M*N - rank};  (time {time.time()-t0:.1f}s)")
