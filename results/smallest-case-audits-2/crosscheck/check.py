"""Exact independent referee checks. Standard library, no audit imports."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
import sys

# Gaussian rationals as coordinate pairs.
def add(z, w):
    return z[0] + w[0], z[1] + w[1]


def mul(z, w):
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c


def inner(z, w):
    return sum(a*b for a, b in zip(z, w))


def norm(z):
    return inner(z, z)


def total(terms):
    z = (0, 0)
    for w in terms:
        z = add(z, w)
    return z


one = (1, 0)
ii = (0, 1)
zero = (0, 0)
roots = (one, ii, (-1, 0), (0, -1))


def determinant(matrix):
    a = [list(map(Q, row)) for row in matrix]
    det = 1
    for j in range(len(a)):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            det = -det
        det *= a[j][j]
        for i in range(j + 1, len(a)):
            multiple = a[i][j] / a[j][j]
            for k in range(j, len(a)):
                a[i][k] -= multiple*a[j][k]
    return det


def bispectrum(v):
    n = len(v)
    return [v[a]*v[b]*v[(a+b) % n] for a, b in product(range(n), repeat=2)]


def check_bispectrum():
    def transform(v):
        # Both signals vanish on odd time indices.
        assert not any(v[1::2])
        return [total(mul((s, 0), roots[-j*k % 4]) for j, s in enumerate(v[::2]))
                for k in range(8)]

    x = [12, 0, -4, 0, -4, 0, -4, 0]
    y = [17, 0, -1, 0, -15, 0, -1, 0]
    if '--corrupt-bispectrum' in sys.argv:
        y[0] += 1
    z, w = transform(x), transform(y)
    assert all(im == 0 for _, im in z + w)
    z, w = [a for a, _ in z], [a for a, _ in w]
    assert bispectrum(z) == bispectrum(w)
    assert z == [0, 16, 16, 16, 0, 16, 16, 16]
    assert w == [0, 32, 4, 32, 0, 32, 4, 32] and y[0] not in x
    for base in (z, [0, 1, 1, 1]):  # also test the N=4 range of Lemma V.1
        for scale in (Q(2, 5), Q(7)):
            twin = [val * scale**(1 if k % 2 else -2) for k, val in enumerate(base)]
            assert bispectrum(base) == bispectrum(twin) and base != twin
    bad = w[:]
    bad[2] += 1
    assert bispectrum(bad) != bispectrum(z)


def amplitude(x, w, shift, k):
    n = len(x)
    assert 4 % n == 0
    return total(mul(mul(x[(shift-j) % n], elem), roots[-(shift-j)*k*(4//n) % 4])
                 for j, elem in enumerate(w))


def data(x, w, shifts):
    return [norm(amplitude(x, w, s, k)) for s in shifts for k in range(len(x))]


def check_stft():
    x = [one, (2, 0)]
    assert data(x, [one], (0, 1)) == data([(-1, 0), x[1]], [one], (0, 1)) == [1, 1, 4, 4]
    assert data(x, [one], (0, 1)) != data(x, [(2, 0)], (0, 1))
    x = [(v, 0) for v in (1, 2, 3, 4)]
    w = [(v, 0) for v in (1, 2, 5)]
    y = [x[2], x[1], x[0], x[3]]
    rows = data(x, w, (0, 2))
    assert rows == data(y, w[::-1], (0, 2)) == [576, 260, 64, 260, 144, 20, 16, 20]
    assert norm(x[0])*norm(y[2]) != norm(y[0])*norm(x[2]) and rows != data(y, w, (0, 2))

    # A transverse slice w0=w1=1, x0 real positive. Coordinates ordered as
    # x0.re, x1.re, x1.im, x2.re, x2.im, x3.re, x3.im, w2.re, w2.im.
    x = [(2, 0), (3, 1), (-1, 4), (2, -3)]
    w = [one, one, (1, 2)]
    jac = []
    for s, k in product((0, 2), range(4)):
        value = amplitude(x, w, s, k)
        row = []
        for side, index, direction in [(0, 0, one)] + [
            (0, j, u) for j in range(1, 4) for u in (one, ii)
        ] + [(1, 2, one), (1, 2, ii)]:
            basis = [zero] * (4 if side == 0 else 3)
            basis[index] = direction
            deriv = amplitude(basis, w, s, k) if side == 0 else amplitude(x, basis, s, k)
            row.append(2 * inner(value, deriv))
        jac.append(row)
    for omitted in range(9):
        minor = determinant([row[:omitted]+row[omitted+1:] for row in jac])
        if minor:
            print("Rank-eight minor, omitted zero-based column", omitted, "det", minor)
            break
    else:
        raise AssertionError("No rank-eight minor")

    # Prop. 3.4, test all three factors together, including reciprocal scaling.
    scales = (Q(2), Q(1, 3))
    def factor(j, window):
        scaling = 1/scales[-j % 2] if window else scales[j % 2]
        exponent = (j+1)//2 if window else j//2
        return (0, scaling*(-1)**exponent)
    y = [mul(v, factor(j, False)) for j, v in enumerate(x)]
    v = [mul(b, factor(j, True)) for j, b in enumerate(w)]
    assert data(x, w, (0, 2)) == data(y, v, (0, 2)) != data(y, w, (0, 2))


def check_affine():
    def response(row, x):
        c, b = row
        return norm(add(mul(c, x), b))

    # Read the coefficients of |cx+b|^2 from its values on test points.
    rows = [(zero, one), (one, zero), (one, one), (one, ii), (ii, one), ((2, -1), (1, 2))]
    def lift(row):
        origin, plus, minus, up = [response(row, z) for z in (zero, one, (-1, 0), ii)]
        quad = Q(plus + minus - 2*origin, 2)
        return quad, plus-origin-quad, up-origin-quad

    def centre(row):
        (a, b), (u, v) = row
        return Q(-u*a-v*b, a*a+b*b), Q(u*b-v*a, a*a+b*b)

    real_rows = [((a, 0), (b, 0)) for a, b in product(range(-1, 2), repeat=2)]
    for frame in combinations_with_replacement(real_rows, 3):
        centres = {centre(r) for r in frame if r[0] != zero}
        assert (len(centres) >= 2) == any(determinant([lift(r)[:2] for r in pair])
                                          for pair in combinations(frame, 2))
    for frame in combinations_with_replacement(rows, 4):
        centres = [centre(r) for r in frame if r[0] != zero]
        noncollinear = any(determinant([(1, *z) for z in triple])
                           for triple in combinations(centres, 3))
        assert noncollinear == any(determinant([lift(r) for r in triple])
                                   for triple in combinations(frame, 3))
    assert determinant([lift(r) for r in rows[1:4]]) == 4
    for frame, x, y in (([(one, one), ((2, 0), (2, 0))], zero, (-2, 0)),
                        ([(one, zero), (one, one), (one, (2, 0))], ii, (0, -1))):
        assert x != y and all(response(r, x) == response(r, y) for r in frame)


def check_detector():
    # Build the forward crop as in (2.10), then use Cramer's rule on its
    # four columns; work at the real eighth roots for k=0 or k=4.
    sites = list(product(range(2), repeat=2))
    for slit in (True, False):
        M = [[int((i-u, j-v) in sites and (not slit or j-v == 1))
              for i, j in sites] for u, v in product((-1, 0), repeat=2)]
        det = determinant(M)
        energies = []
        for p, q in product((0, 1), repeat=2):
            b = [(-1)**((u*p+(v-2)*q) % 2) for u, v in product((-1, 0), repeat=2)]
            def component(col):
                return determinant([row[:col]+[val]+row[col+1:] for row, val in zip(M, b)]) / det
            energies.append(sum(component(j)**2 for j in range(4)))
        assert energies == ([2, 2, 10, 10] if slit else [1, 5, 5, 25])


def check_alphabets():
    def lag(word, t):
        return total(mul(z, (a, -b)) for j, z in enumerate(word)
                     for a, b in [word[(j+t) % len(word)]])
    def distances(word):
        n = len(word)
        return Counter((tuple(sorted((word[i], word[j]))), min(j-i, n-j+i))
                       for i, j in combinations_with_replacement(range(n), 2))

    z = (zero, one, ii)
    assert distances(z) == distances(z[::-1])
    assert lag(z, 1) == (0, -1) and lag((zero, ii, one), 1) == lag(z[::-1], 1) == ii
    assert distances(z) == distances((zero, ii, one))
    assert lag(z, 0) == lag(z[::-1], 0)

    # Thm 3.1: polynomial coefficients of the two-letter real autocorrelation.
    for n in range(1, 8):
        words = list(product((0, 1), repeat=n))
        signatures = []
        for w in words:
            hist = distances(w)
            sig = tuple(tuple(sum(w[j]+w[(j+t)%n] == s for j in range(n))
                              for s in range(3)) for t in range(n))
            signatures.append((sig, *(tuple(hist[(c, d)] for d in range(n//2+1))
                                       for c in ((0, 0), (1, 1))), hist))
        for a, b in combinations(signatures, 2):
            assert len({x == y for x, y in zip(a, b)}) == 1


if __name__ == '__main__':
    check_bispectrum()
    check_stft()
    check_affine()
    check_detector()
    check_alphabets()
    print("All seven disputed items and passes 8, 9 and 20 checked.")
