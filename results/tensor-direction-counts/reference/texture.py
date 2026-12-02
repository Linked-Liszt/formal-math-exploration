"""Complete Friedel pole figures. kappa uses normalized Haar/sphere measures.
Degrees are nonnegative even integers. Miller indices are integral and the metric is positive rational.
"""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product, count, combinations
from math import gcd

import mpmath as mp
import sympy as sp
from .scalars import scalar, integer


def degree(l):
    l = integer(l, "l")
    if type(l) is not int or l < 0 or l % 2:
        raise ValueError("need nonnegative even degree")


def dimension(l, group):
    l = integer(l,"degree")
    degree(l)
    if group == "O":
        return sum((l - 6 * b) % 4 == 0 for b in range(l // 6 + 1))
    if group == "T":
        return dimension(l, "O") + (dimension(l - 6, "O") if l >= 6 else 0)
    if group == "C6":
        return 1 + 2 * (l // 6)
    if group == "D6":
        return 1 + l // 6
    if group == "1":
        return 2 * l + 1
    raise ValueError("groups: O, T, D6, C6, 1")


def pole(h):
    h = tuple(integer(x,"Miller index") for x in h)
    if len(h) != 3 or any(type(i) is not int for i in h) or not any(h):
        raise ValueError("nonzero integer Miller triple required")
    g = gcd(*h)
    return tuple(i // g for i in h)


@lru_cache(None)
def _orbit(h, group):
    if group == "1":
        return (h,)
    if group in ("O", "T"):
        perms = permutations(h) if group == "O" else (h, h[1:] + h[:1], h[2:] + h[:2])
        return sorted(
            {
                tuple(x * s for x, s in zip(p, signs))
                for p in perms
                for signs in product((-1, 1), repeat=3)
            }
        )
    a, b, c = h
    pts = set()
    for _ in range(6):
        for z in (c, -c):
            pts.add((a, b, z))
            if group == "D6":
                pts.add((b, a, z))
        a, b = -b, a + b
    return sorted(pts)


def _dot(h, k, group, eta):
    a, b, c = h
    d, e, f = k
    if group in ("C6", "D6"):
        return Q(4 * a * d + 2 * a * e + 2 * b * d + 4 * b * e, 3) + eta * c * f
    return a * d + b * e + c * f


@lru_cache(None)
def _even_legendre(l, t2):
    # P_(2j)(t) and P_(2j+1)(t)/t, including the removable zero.
    a, b = Q(1), Q(1)
    for j in range(2, l + 1, 2):
        a = ((2 * j - 1) * t2 * b - (j - 1) * a) / j
        b = ((2 * j + 1) * a - j * b) / (j + 1)
    return a


@lru_cache(None)
def _kernel(l, h, k, group, eta):
    den = _dot(h, h, group, eta) * _dot(k, k, group, eta)
    vals = _orbit(k, group)
    return sum(
        _even_legendre(l, Q(_dot(h, v, group, eta) ** 2, den)) for v in vals
    ) / len(vals)


def gram(l, H, K, group, eta):
    l = integer(l, "degree")
    H, K = ([pole(h) for h in seq] for seq in (H, K))
    eta = Q(scalar(eta, "metric"))
    return sp.Matrix(len(H), len(K), lambda i, j: _kernel(l, H[i], K[j], group, eta))


def extremes(G, rank):
    rank = integer(rank, "rank")
    G = sp.Matrix(G).applyfunc(lambda v: scalar(v, "Gram entry"))
    if not rank:
        return None
    # Use the exact rank to select the nonzero eigenvalues.
    with mp.workdps(70):
        mat = mp.matrix(
            [[mp.mpf(int(x.p)) / int(x.q) for x in row] for row in G.tolist()]
        )
        eig = list(mp.eigsy(mat, eigvals_only=True))
        if eig[-rank] <= 0:
            raise ArithmeticError("increase spectral precision")
        return mp.sqrt(eig[-rank]), mp.sqrt(eig[-1])


def anchors():
    for n in count(1):
        for h in product(range(-n, n + 1), repeat=3):
            if max(map(abs, h)) == n and gcd(*h) == 1:
                yield h


def _complete_basis(l, group, eta, initial=()):
    basis = list(initial)
    stream = anchors()
    while len(basis) < dimension(l, group):
        trial = basis + [next(stream)]
        if gram(l, trial, trial, group, eta).det() != 0:
            basis = trial
    return basis


def texture(reflections, L, crystal, sample="1", eta=Q(3, 8)):
    """eta=(a/c)^2 for 3-index hexagonal Miller coordinates. Groups as in dimension.
    A null vector c denotes sum_j c[j] K_l(.,anchor[j]); repeat in each
    invariant sample harmonic row. sample_basis lists tesseral orders for sample 1
    (negative sine, positive cosine), or kernel anchors for the sample group. Entries with no sample or crystal modes omitted.
    """
    L = integer(L,"degree")
    degree(L)
    eta = scalar(eta,"metric")
    if not eta.is_Rational:
        raise ValueError("metric requires a rational number")
    eta = Q(eta)
    if eta <= 0:
        raise ValueError("positive reciprocal metric required")
    H = [pole(h) for h in reflections]
    blocks = {}
    extrema = []
    injective = True
    for l in range(0, L + 1, 2):
        d, s = dimension(l, crystal), dimension(l, sample)
        if not d * s:
            continue
        G = gram(l, H, H, crystal, eta)
        piv = G.rref()[1]
        rank = len(piv)
        basis = _complete_basis(l, crystal, eta, (H[i] for i in piv))
        sample_basis = (
            list(range(-l, l + 1)) if sample == "1" else _complete_basis(l, sample, eta)
        )
        E = gram(l, H, basis, crystal, eta)
        lim = extremes(G, rank)
        if lim:
            extrema.append(lim)
        injective &= rank == d
        with mp.workdps(70):
            cond = lim[1] / lim[0] if rank == d else mp.inf
        blocks[l] = dict(
            rank=s * rank,
            hidden=s * (d - rank),
            anchors=basis,
            sample_rows=s,
            sample_basis=sample_basis,
            null=E.nullspace(),
            kappa=cond,
        )
    with mp.workdps(70):
        cond = (
            max(v[1] for v in extrema) / min(v[0] for v in extrema)
            if injective
            else mp.inf
        )
    return blocks, cond


def minimum_subsets(menu, L, crystal, sample="1", eta=Q(3, 8)):
    """All smallest subsets matching the visible space of this finite menu."""
    L = integer(L,"degree")
    degree(L)
    H = [pole(h) for h in menu]
    eta = scalar(eta,"metric")
    if not eta.is_Rational:
        raise ValueError("metric requires a rational number")
    eta = Q(eta)
    if eta <= 0:
        raise ValueError("positive metric required")
    blocks = [
        gram(l, H, H, crystal, eta)
        for l in range(0, L + 1, 2)
        if dimension(l, crystal) * dimension(l, sample)
    ]
    targets = [G.rank() for G in blocks]
    for n in range(max(targets, default=0), len(H) + 1):
        hits = [
            I
            for I in combinations(range(len(H)), n)
            if all(G.extract(I, I).rank() == r for G, r in zip(blocks, targets))
        ]
        if hits:
            return hits
