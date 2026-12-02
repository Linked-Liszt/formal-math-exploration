"""Shared exact arithmetic and finite measurement operators."""
from fractions import Fraction
from math import gcd
from random import Random


def rref(rows):
    rows = [list(map(Fraction, row)) for row in rows]
    pivots = []
    for j in range(len(rows[0]) if rows else 0):
        i = len(pivots)
        k = next((k for k in range(i, len(rows)) if rows[k][j]), None)
        if k is None:
            continue
        rows[i], rows[k] = rows[k], rows[i]
        rows[i] = [v / rows[i][j] for v in rows[i]]
        for k, row in enumerate(rows):
            if k != i and row[j]:
                rows[k] = [a - row[j]*b for a,b in zip(row, rows[i])]
        pivots.append(j)
    return rows, pivots


# Gaussian integers as pairs. Conjugation and all products are exact.
def mul(z,w):
    a,b = z
    c,d = w
    return a*c-b*d, a*d+b*c


def conj(z):
    return z[0], -z[1]


def norm(z):
    return z[0]**2 + z[1]**2


def sample(rng, n):
    return [(rng.randrange(1,16), rng.randrange(-9,10)) for _ in range(n)]


def stft(x, w, step):
    """All circular autocorrelations of windowed frames (DFT equals intensities)."""
    n = len(x)
    padded = list(w) + [(0,0)]*(n-len(w))
    result = []
    for r in range(n // gcd(step,n)):
        frame = [mul(z,padded[(r*step-j)%n]) for j,z in enumerate(x)]
        for lag in range(n):
            terms = [mul(z,conj(frame[(j+lag)%n])) for j,z in enumerate(frame)]
            result.append(tuple(map(sum,zip(*terms))))
    return result
