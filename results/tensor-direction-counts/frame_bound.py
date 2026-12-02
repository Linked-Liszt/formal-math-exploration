"""Interval cover of RP²; independent global upper bounds on angular kappa."""

from itertools import combinations
from math import prod, isqrt
from flint import arb
from schedules import AXES, W, cross, dot

GRID = 2**20


def unit(v):
    norm = sum(x * x for x in v).sqrt()
    if not norm > 0:
        return None
    return tuple(x / norm for x in v)


def directions(k, axes, oblique):
    out = []
    for a in axes:
        n = cross(k, a)
        if not oblique:
            b = unit(n)
            if b:
                out.append(b)
            continue
        s = dot(n, n)
        if not s > 1:
            continue
        u = cross(n, k)
        t = (s - 1).sqrt()
        for sign in (-1, 1):
            out.append(tuple((x + sign * t * y) / s for x, y in zip(u, n)))
    return out


def upper(k, axes, L, oblique):
    beams = directions(k, axes, oblique)
    d = L + 1
    if len(beams) < d:
        return None
    # Lower bounds on |sin(phi_i-phi_j)|. Unit vectors lie in the common plane.
    n = len(beams)
    gaps = [[0] * n for _ in beams]
    for i, j in combinations(range(n), 2):
        v = cross(beams[i], beams[j])
        # max absolute coordinate <= vector norm; floor after outward rounding.
        g = max(x.abs_lower() for x in v)
        g = int((g * GRID).lower().floor().unique_fmpz())
        gaps[i][j] = gaps[j][i] = max(g, 0)
    # Select rows with a large product of distances. Every successful subset is a proof.
    best = 0
    for first in range(n):
        I = [first]
        weights = gaps[first][:]
        while len(I) < d and max(weights) > 0:
            j = weights.index(max(weights))
            I.append(j)
            weights = [a * b for a, b in zip(weights, gaps[j])]
        if len(I) == d:
            val = min(prod(gaps[i][j] for j in I if j != i) for i in I)
            best = max(best, val)
    if not best:
        return None
    # ||V|| <= sqrt(N*d); ||V_I^-1|| <= sqrt(d)/min product of sines.
    N = len(axes) * (2 if oblique else 1)
    num = (isqrt(N) + 1) * d * GRID**L
    return (num + best - 1) // best


def cover(L, oblique, max_depth=32, axes=None, limit=None):
    if axes is None:
        axes = W[: L // 2 + 2] if oblique else AXES[: L + 3]
    stack = [(i, 0, 0, 0) for i in range(3)]
    cells = 0
    bound = 0
    deep = 0
    while stack:
        face, x, y, level = stack.pop()
        den = 2**level
        side = lambda j: arb((2 * j + 1) / den - 1, 1 / den)
        xyz = [side(x), side(y)]
        xyz.insert(face, arb(1))
        # Square rather than interval x*x when a component straddles zero.
        norm = sum(z**2 for z in xyz).sqrt()
        if norm > 0:
            val = upper(tuple(z / norm for z in xyz), axes, L, oblique)
        else:
            val = None
        if val and (limit is None or val <= limit):
            bound = max(bound, val)
            deep = max(deep, level)
            cells += 1
        else:
            if level >= max_depth:
                raise ValueError("unresolved cell")
            stack.extend(
                (face, 2 * x + i, 2 * y + j, level + 1)
                for i in range(2)
                for j in range(2)
            )
    return cells, deep, bound


if __name__ == "__main__":
    from generate import save

    rows = []
    for L in (2, 4, 6, 8):
        for ob in (False, True):
            rows.append((L, "oblique" if ob else "ordinary", *cover(L, ob)))
    rows.append(
        (
            2,
            "60deg_orthogonal",
            *cover(2, True, axes=[(2, 0, 0), (0, 2, 0), (0, 0, 2)], limit=100),
        )
    )
    save("saxs_global_bounds.csv", "L scan leaf_cells max_depth kappa_upper", rows)
