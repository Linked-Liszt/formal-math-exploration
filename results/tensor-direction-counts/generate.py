"""Regenerate CSVs beside this file. --check compares instead of writing."""

import csv, io, sys, math
from pathlib import Path
from itertools import combinations
from functools import lru_cache

import numpy as np
from reference.texture import Q, sp, mp, dimension, gram, extremes
from reference.saxs import saxs
from schedules import AXES, W, ordinary_certificate, oblique_certificate, dot

ROOT = Path(__file__).resolve().parent
MENU = {
    "O": [
        (1, 0, 0),
        (1, 1, 0),
        (1, 1, 1),
        (2, 1, 0),
        (2, 1, 1),
        (2, 2, 1),
        (3, 1, 0),
        (3, 1, 1),
        (3, 2, 1),
    ],
    "D6": [
        (0, 0, 1),
        (1, 0, 0),
        (1, 1, 0),
        (1, 0, 1),
        (1, 0, 2),
        (1, 0, 3),
        (1, 1, 2),
        (2, 1, 1),
        (2, 1, 3),
    ],
}
ETA = Q(3, 8)


def save(name, header, rows):
    f = io.StringIO()
    w = csv.writer(f, lineterminator="\n")
    w.writerow(header.split())
    w.writerows(rows)
    p = ROOT / name
    if "--check" in sys.argv:
        assert p.read_text() == f.getvalue(), name
    else:
        p.write_text(f.getvalue())


@lru_cache(None)
def coeffs(l, m):
    t = sp.Symbol("t")
    return [
        (e[0], Q(c)) for e, c in sp.Poly(sp.diff(sp.legendre(l, t), t, m), t).terms()
    ]


def tesseral(l, m, X, Y, Z):
    # Squared Cartesian coordinates. m is even, so all powers are integers.
    az = sum(
        (-1) ** j * math.comb(m, 2 * j) * X ** (m // 2 - j) * Y**j
        for j in range(m // 2 + 1)
    )
    return az * sum(
        c * Z ** (e // 2) * (X + Y + Z) ** ((l - m - e) // 2) for e, c in coeffs(l, m)
    )


def independent(l, H, g):
    rows = []
    for x, y, z in H:
        if g in ("D6", "C6"):
            args = (x * x, Q((x + 2 * y) ** 2, 3), ETA * z * z)
            rows.append([tesseral(l, m, *args) for m in range(0, l + 1, 6)])
            if g == "C6":
                # sqrt(3) times imaginary part of (x+iy)^m, in Q.
                for m in range(6, l + 1, 6):
                    Y = args[1]
                    az = sum(
                        (-1) ** j
                        * math.comb(m, 2 * j + 1)
                        * x ** (m - 2 * j - 1)
                        * (x + 2 * y)
                        * Y**j
                        for j in range(m // 2)
                    )
                    rows[-1].append(
                        az
                        * sum(
                            c * args[2] ** (e // 2) * sum(args) ** ((l - m - e) // 2)
                            for e, c in coeffs(l, m)
                        )
                    )
        else:
            a, b, c = x * x, y * y, z * z
            rows.append(
                [
                    sum(tesseral(l, m, *v) for v in ((a, b, c), (b, c, a), (c, a, b)))
                    for m in range(0, l + 1, 4 if g == "O" else 2)
                ]
            )
        norm2 = sum(args) if g in ("D6", "C6") else a + b + c
        rows[-1] = [Q(v, norm2 ** (l // 2)) for v in rows[-1]]
    return sp.Matrix(rows)


def exact_rank(M):
    return M.to_DM().rank()


def texture_tables():
    selected = []
    allsets = []
    blocks = []
    menus = []
    for g, H in MENU.items():
        graphs = []
        arrays = []
        evaluations = []
        independent_eval = []
        dims = []
        for l in range(0, 49, 2):
            d = dimension(l, g)
            G = gram(l, H, H, g, ETA)
            E = independent(l, H, g)
            assert exact_rank(E) == exact_rank(G) == d
            graphs.append(G)
            arrays.append(np.array(G, dtype=float))
            evaluations.append(G[:, list(G.rref()[1])])
            independent_eval.append(E[:, list(E.rref()[1])])
            dims.append(d)
            # Compare both row matroids by an exact change of basis on the full menu.
            U, V = evaluations[-1], independent_eval[-1]
            assert exact_rank(U.row_join(V)) == d
            for n in range(1, len(H) + 1):
                r = exact_rank(E[:n, :])
                menus.append((g, l, n, d, r, r * (2 * l + 1), (d - r) * (2 * l + 1)))

        @lru_cache(None)
        def row_rank(i, I):
            return exact_rank(evaluations[i][list(I), :])

        for k in range(25):
            ds = dims[: k + 1]
            n = max(ds)
            valid = []
            for I in combinations(range(len(H)), n):
                if all(row_rank(i, I) == d for i, d in enumerate(ds)):
                    valid.append(I)
                    allsets.append((g, 2 * k, " ".join(map(str, I))))
            assert valid

            def score(I):
                low = min(
                    np.linalg.eigvalsh(A[np.ix_(I, I)])[-d]
                    for A, d in zip(arrays, ds)
                    if d
                )
                return low

            I = max(valid, key=score)
            bounds = []
            for i, d in enumerate(ds):
                val = extremes(graphs[i].extract(I, I), d)
                if val:
                    bounds.append(val)
                blocks.append(
                    (
                        g,
                        2 * k,
                        2 * i,
                        d,
                        d * (4 * i + 1),
                        0,
                        mp.nstr(val[0], 18) if val else "",
                        mp.nstr(val[1], 18) if val else "",
                    )
                )
            with mp.workdps(70):
                kap = max(x[1] for x in bounds) / min(x[0] for x in bounds)
            selected.append(
                (g, 2 * k, n, len(valid), " ".join(map(str, I)), mp.nstr(kap, 18))
            )
    save(
        "texture_designs.csv",
        "group L n qualifying_minimal_lists selected_indices kappa",
        selected,
    )
    save("texture_sets.csv", "group L indices", allsets)
    save(
        "texture_blocks.csv",
        "group L degree invariant_dim rank hidden sigma_min sigma_max",
        blocks,
    )
    save(
        "texture_prefixes.csv",
        "group degree menu_prefix invariant_dim crystal_rank rank hidden",
        menus,
    )


def saxs_tables():
    ordinary_certificate(AXES)
    oblique_certificate(W)
    rows = []
    ranks = []
    for L in (2, 4, 6, 8, 10, 12):
        for m in range(L + 3):
            d = math.comb(L + 2, 2)
            h = math.comb(L - m + 2, 2) if m <= L else 0
            ranks.append((L, m, d - h, h))
        for mode in ("ordinary", "oblique"):
            axes = AXES[: L + 3] if mode == "ordinary" else W[: L // 2 + 2]
            rings = [(a, Q(0) if mode == "ordinary" else Q(1, dot(a, a))) for a in axes]
            for k in ((0, 0, 1), (1, 2, 3), axes[0]):
                v = saxs(L, k, cones=rings)
                rows.append(
                    (
                        L,
                        mode,
                        len(rings),
                        str(k),
                        v["count"],
                        v["rank"],
                        len(v["multipliers"]),
                        mp.nstr(v["kappa"], 18),
                    )
                )
    save("saxs_ranks.csv", "L eligible_planes rank hidden", ranks)
    save(
        "saxs_schedules.csv",
        "L scan series frequency eligible_planes rank hidden kappa",
        rows,
    )


if __name__ == "__main__":
    saxs_tables()
    texture_tables()
