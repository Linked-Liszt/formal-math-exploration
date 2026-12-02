"""Exact fixture checks and illustrative float64 table. NumPy, <2 s, <100 MB."""
from fractions import Fraction as Q
from math import sqrt


def main():
    # Constant Fourier column for a single allowed lag, all masks of the given size.
    for n, b in [(7, 1), (7, 3), (7, 5), (64, 9)]:
        s2 = Q(n-b, n)
        assert s2 + Q(b, n) == 1 and Q(b, n)/s2 == Q(b, n-b)
    # Cyclotomic integer sums on a prime grid. In Z[z]/(1+z+...+z^6),
    # reduce a coefficient vector by eliminating its last coefficient.
    for lag in range(7):
        coeff = [0]*7
        for freq in range(7):
            coeff[(lag*freq) % 7] += 1
        assert [a-coeff[-1] for a in coeff[:-1]] == [7*int(lag == 0)]+[0]*5
    # Nontrivial lag domain {-1,0,1}, length 17.
    for r in range(3):
        stop = {j % 17 for j in range(-r, r+1)}
        q = Q(len(stop)*3, 17)
        assert 1-q > 0
    # 16x16, width 3: Fourier block squared Frobenius norm
    assert Q(9*25, 256) == Q(225, 256)
    import numpy as np
    for n, width, side in [(8, 3, 1), (8, 3, 3), (9, 3, 3), (16, 3, 3), (16, 4, 5)]:
        lags = np.arange(1-width, width)
        blocked = np.arange(-(side//2), side//2+1)
        block = np.exp(-2j*np.pi*np.outer(blocked, lags)/n)/sqrt(n)
        t = np.linalg.svd(block, compute_uv=False)[0]**2
        # Independent numerical check on the actual measured 2D block, including
        # wrapped corner lags. This compares the predicted gain and its witness.
        coords = np.arange(n)
        full_axis = np.exp(-2j*np.pi*np.outer(coords, lags)/n)/sqrt(n)
        full = np.kron(full_axis, full_axis)
        mask = np.isin(coords, blocked % n)
        missing = np.outer(mask, mask).ravel()
        u, sing, vh = np.linalg.svd(full[~missing], full_matrices=False)
        s = sqrt(1-t*t)
        assert abs(s-sing[-1]) < 1e-11
        recovered = vh[-1].conj()/sing[-1]
        assert np.linalg.norm(full[~missing] @ recovered - u[:, -1]) < 1e-11
        assert abs(np.linalg.norm(full[missing] @ recovered)-t/s) < 1e-10
        print(f"{n:2} {width} {side} {s:.7f} {1/s:.6f} {t/s:.6f}")


if __name__ == "__main__":
    main()
