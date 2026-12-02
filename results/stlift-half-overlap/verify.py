"""Exact STliFT certificates. Standard library only, under 1 MB of matrix data."""
from fractions import Fraction as F

# Each matrix is three times the flat-window competitor at the displayed signal.
CERTIFICATES = [
    (2, [-1, 1, 1, 4, -1, -4, -1, 4, 3], [
        [3, 1, -3, 2, -6, 0, 3, 0, -2],
        [1, 2, -1, 2, -3, -1, 1, 1, 0],
        [-3, -1, 4, -2, 7, -1, -4, 1, 3],
        [2, 2, -2, 31, 6, -31, -12, 31, 29],
        [-6, -3, 7, 6, 20, -12, -14, 12, 17],
        [0, -1, -1, -31, -12, 37, 18, -36, -36],
        [3, 1, -4, -12, -14, 18, 14, -18, -21],
        [0, 1, 1, 31, 12, -36, -18, 37, 36],
        [-2, 0, 3, 29, 17, -36, -21, 36, 38],
    ]),
    (3, [-3, 1, 2, 2, 3, -3, 2, 2, -3, -4, 6, -3], [
        [27, 2, -10, -18, -5, -10, -3, 3, -7, 2, 5, -4],
        [2, 4, 0, -2, 2, -2, 6, 3, -8, -1, 11, -8],
        [-10, 0, 8, 7, 8, 1, 5, 3, -2, -7, 10, -5],
        [-18, -2, 7, 15, 1, 9, 0, -5, 7, 2, -9, 5],
        [-5, 2, 8, 1, 34, -12, 9, 18, -6, -36, 44, -18],
        [-10, -2, 1, 9, -12, 13, -5, -11, 9, 15, -26, 13],
        [-3, 6, 5, 0, 9, -5, 19, 10, -19, -6, 33, -23],
        [3, 3, 3, -5, 18, -11, 10, 16, -12, -21, 35, -18],
        [-7, -8, -2, 7, -6, 9, -19, -12, 27, 4, -38, 28],
        [2, -1, -7, 2, -36, 15, -6, -21, 4, 44, -46, 17],
        [5, 11, 10, -9, 44, -26, 33, 35, -38, -46, 99, -54],
        [-4, -8, -5, 5, -18, 13, -23, -18, 28, 17, -54, 36],
    ]),
]


def check_positive_definite(matrix):
    """Positive scalar pivots of successive exact Schur complements give LDL*."""
    while matrix:
        pivot = matrix[0][0]
        assert pivot > 0, pivot
        matrix = [
            [row[j] - row[0] * matrix[0][j] / pivot for j in range(1, len(row))]
            for row in matrix[1:]
        ]


def check(step, signal, numerator, weight, expected_gap):
    n = len(signal)
    width = 2 * step
    window = [weight if k % step == 0 else 1 for k in range(width)]
    assert 2 * width <= n and 4 * step <= n and all(window)
    indices = range(n)
    scales = [weight if i % step == 0 else 1 for i in indices]
    x = [F(signal[i], scales[i]) for i in indices]
    X = [[F(numerator[i][j], 3 * scales[i] * scales[j]) for j in indices]
         for i in indices]
    assert all(X[i][j] == X[j][i] for i in indices for j in indices)
    H = [[X[i][j] - x[i]*x[j] for j in indices] for i in indices]
    assert any(value for row in H for value in row)
    gap = sum(H[i][i] for i in indices)
    assert gap == expected_gap

    # Vary the actual frame index first. Collect every coefficient of the
    # measurement difference as a Laurent polynomial in exp(-2 pi i m/N).
    for end in range(0, n + width - 1, step):
        mask = [window[end-i] if 0 <= end-i < width else 0 for i in indices]
        coeff = [F(0) for _ in range(2*n-1)]
        for i in indices:
            for j in indices:
                coeff[n-1+i-j] += mask[i] * mask[j] * H[i][j]
        assert all(c == 0 for c in coeff), (end, coeff)

    margin, radius = F(1, 256), F(1, 10000)
    check_positive_definite([
        [X[i][j] - (margin if i == j else 0) for j in indices] for i in indices
    ])
    assert min(map(abs, x)) > radius
    assert sum(v*v for v in x) < 12**2
    assert 2*12*radius + radius**2 < margin
    print(f"N={n} L={step} W={width} M={4*step}..{n} w={window} "
          f"tr(X)-tr(xx*)={gap}, complex ball radius {radius}: passed")


if __name__ == "__main__":
    for (step, signal, numerator), gap in zip(CERTIFICATES, [-10, F(-3, 2)]):
        check(step, signal, numerator, 1, 0)
        check(step, signal, numerator, 2, gap)
