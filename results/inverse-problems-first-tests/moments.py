"""Exact projected Haar-moment Jacobian; see PROOF.md. Requires numpy."""

from itertools import combinations_with_replacement
from math import comb, prod
from random import Random
import sys
import numpy as np

P = 65537


def coefficient(l, k, m, c, s):
    """Coefficient of X^(l+k) in (cX+sY)^(l+m) (-sX+cY)^(l-m)."""
    a, b = l + m, l - m
    return (
        sum(
            comb(a, i)
            * comb(b, l + k - i)
            * pow(c, i + b - (l + k - i), P)
            * pow(s, a - i + l + k - i, P)
            * (-1) ** (l + k - i)
            for i in range(max(0, l + k - b), min(a, l + k) + 1)
        )
        % P
    )


def quadrature(degree):
    # Integrate the Lagrange basis for t = cos(beta/2)^2 on [0,1].
    nodes, seen = [], set()
    for u in range(P):
        inv = pow(1 + u * u, -1, P)
        c, s = (1 - u * u) * inv % P, 2 * u * inv % P
        if c * c % P not in seen:
            seen.add(c * c % P)
            nodes.append((c, s))
        if len(nodes) == degree + 1:
            break
    t = [c * c % P for c, s in nodes]
    weights = []
    for i, x in enumerate(t):
        poly = [1]
        for j, y in enumerate(t):
            if i != j:
                poly = [(a - y * b) % P for a, b in zip([0] + poly, poly + [0])]
        weights.append(
            sum(v * pow(j + 1, -1, P) for j, v in enumerate(poly))
            * pow(prod(x - y for y in t if y != x), -1, P)
            % P
        )
    assert all(
        sum(w * pow(x, j, P) for w, x in zip(weights, t)) % P == pow(j + 1, -1, P)
        for j in range(degree + 1)
    )
    return nodes, np.array(weights, dtype=np.int64)


def run(F):
    basis = [(l, m) for l in range(1, F + 1) for m in range(-l, l + 1)]
    output = [(s, k) for s in range(2) for k in range(-F, F + 1)]
    nodes, weights = quadrature(3 * F)
    N = 1 << (3 * F).bit_length()
    z = pow(3, (P - 1) // N, P)
    assert pow(z, N // 2, P) == P - 1
    phases = np.array([[pow(z, m * g, P) for l, m in basis] for g in range(N)])
    rng = Random(4711)
    D = len(basis)
    point = np.array([[rng.randrange(P) for _ in basis] for s in range(2)])
    if not 2 <= F <= 12:
        raise ValueError("certified range of this int64 implementation is F=2,...,12")
    # Infinitesimal common rotations after complexification: X d/dY, Y d/dX,
    # and X d/dX - Y d/dY. They must annihilate each moment differential.
    tangent = np.zeros((2, D, 3), dtype=np.int64)
    for j, (l, m) in enumerate(basis):
        if m < l:
            tangent[:, j + 1, 0] = (l - m) * point[:, j]
        if m > -l:
            tangent[:, j - 1, 1] = (l + m) * point[:, j]
        tangent[:, j, 2] = 2 * m * point[:, j]
    tangent = tangent.reshape(2 * D, 3) % P
    derivatives, values = [], []
    # Shape of each derivative tensor: beta nodes, phase samples, input coordinates.
    for s, k in output:
        mat = np.array(
            [
                [
                    coefficient(l, k, m, c, b) * coefficient(l, 0, k, 1, 1) % P
                    if abs(k) <= l
                    else 0
                    for l, m in basis
                ]
                for c, b in nodes
            ]
        )
        derivative = (mat[:, None, :] * phases[None, :, :] % P).reshape(-1, D)
        derivatives.append(derivative)
        values.append(derivative @ point[s] % P)
    weights = np.repeat(weights * pow(N, -1, P) % P, N)
    pivots = {}
    kept = []
    determinant = 1
    for degree in (2, 3):
        for row in combinations_with_replacement(range(len(output)), degree):
            if sum(output[i][1] for i in row):
                continue
            v = np.zeros((2, D), dtype=np.int64)
            for j, i in enumerate(row):
                w = weights.copy()
                for h, id2 in enumerate(row):
                    if h != j:
                        w = w * values[id2] % P
                v[output[i][0]] += w @ derivatives[i]
            v = v.reshape(-1) % P
            assert not np.any(v @ tangent % P)
            for col, old in pivots.items():
                v = (v - v[col] * old) % P
            indices = np.flatnonzero(v)
            if len(indices):
                col = int(indices[0])
                pivot = int(v[col])
                determinant = determinant * pivot % P
                pivots[col] = v * pow(pivot, -1, P) % P
                kept.append(row)
        if degree == 2:
            assert len(kept) == 3 * F
    print("F, rank, determinant (pivot order):", F, len(kept), determinant, flush=True)
    assert len(kept) == 2 * D - 3
    return kept, list(pivots), determinant


if __name__ == "__main__":
    for F in map(int, sys.argv[1:] or [6, 7, 8, 9, 10, 11, 12]):
        run(F)
