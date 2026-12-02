"""Degree-pure SAXS edge cases, and rational pole-figure lower frame bounds."""

import csv, math
from generate import ROOT, MENU, ETA, gram, dimension, mp, sp, save
from reference.saxs import mono, monval


def pure():
    cases = {
        "one": [(1, 0)],
        "orthogonal": [(1, 0), (0, 1)],
        "quarter_turn_and_diagonal": [(1, 0), (0, 1), (1, 1)],
        "generic_pair": [(1, 0), (1, 2)],
    }
    rows = []
    for l in range(2, 13, 2):
        base = list(mono(l))
        lap = sp.zeros(len(list(mono(l - 2))), len(base))
        lookup = {e: i for i, e in enumerate(mono(l - 2))}
        for j, e in enumerate(base):
            for i, h in enumerate(e):
                if h >= 2:
                    v = list(e)
                    v[i] -= 2
                    lap[lookup[tuple(v)], j] += h * (h - 1)
        for name, angles in cases.items():
            # Imaginary powers test the projective longitude congruence.
            hidden = sum(
                all(sp.im((a + sp.I * b) ** j).expand() == 0 for a, b in angles)
                for j in range(1, l + 1)
            )
            samples = sp.Matrix(
                [
                    [monval((a, b, z), e) for e in base]
                    for a, b in angles
                    for z in range(l + 1)
                ]
            )
            rank = lap.col_join(samples).to_DM().rank() - lap.to_DM().rank()
            assert rank + hidden == 2 * l + 1
            rows.append((l, name, rank, hidden))
    save("saxs_pure.csv", "degree longitude_schedule rank hidden", rows)


def texture_bounds():
    out = []
    entries = list(csv.DictReader((ROOT / "texture_designs.csv").open()))
    entries.extend(
        [
            dict(group="O", L=22, selected_indices="0 1 2"),
            dict(group="D6", L=22, selected_indices="0 1 2 3 4 5"),
        ]
    )
    for record in entries:
        g = record["group"]
        L = int(record["L"])
        I = record["selected_indices"]
        H = [MENU[g][int(j)] for j in I.split()]
        lower = 1
        low_num = []
        from reference.texture import extremes

        for l in range(0, L + 1, 2):
            d = dimension(l, g)
            if d:
                G = gram(l, H, H, g, ETA)
                coeff = G.charpoly().all_coeffs()
                # e_d/e_(d-1)=1/sum_j 1/lambda_j <= smallest nonzero eigenvalue.
                lower = min(lower, -coeff[d] / coeff[d - 1])
                low_num.append(extremes(G, d)[0])
        assert lower > 0
        with mp.workdps(70):
            cond = mp.sqrt(len(H)) / min(low_num)
        out.append(
            (
                g,
                L,
                I,
                str(lower),
                int(sp.ceiling(sp.sqrt(len(H) / lower))),
                mp.nstr(cond, 18),
            )
        )
    save(
        "texture_frame_bounds.csv",
        "group L indices lower_squared_frame kappa_upper kappa",
        out,
    )


def exceptional_schedules():
    from reference.saxs import saxs
    from fractions import Fraction

    rows = []
    for L in range(2, 13, 2):
        cases = [
            ("coplanar_axes", [(1, j, 0) for j in range(L + 3)], 0, (1, -1, 0)),
            (
                "orthogonal_45_tangent",
                [(1, 0, 0), (0, 1, 0)],
                Fraction(1, 2),
                (1, 1, 0),
            ),
            ("orthogonal_45_axial", [(1, 0, 0), (0, 1, 0)], Fraction(1, 2), (1, 0, 0)),
            ("coaxial_multitilt", [(0, 0, 1)] * 3, None, (1, 0, 10)),
        ]
        for name, axes, c, k in cases:
            cs = [0, Fraction(1, 16), Fraction(1, 9)] if c is None else [c] * len(axes)
            result = saxs(L, k, cones=list(zip(axes, cs)))
            # Independent analytic plane counts at these labelled strata.
            m = 2 if name == "orthogonal_45_axial" else 1
            assert result["count"] == m
            expected = sum(min(m, j + 1) for j in range(L + 1))
            assert result["rank"] == expected
            rows.append((L, name, str(k), m, expected, len(result["multipliers"])))
    save(
        "saxs_exceptions.csv", "L schedule frequency eligible_planes rank hidden", rows
    )


def two_mounts():
    from reference.saxs import saxs
    from fractions import Fraction

    rows = []
    for L in range(2, 13, 2):
        d = L + 1
        tilts = [Fraction(j, L + 2) for j in range(L // 2 + 1)]
        cones = [(a, c * c) for a in [(1, 0, 0), (0, 1, 0)] for c in tilts]
        # 2/pi > 1/2 in the lower bound on projective meridian separation.
        upper = sp.ceiling(
            sp.sqrt(2 * d) * d * (2 * (L + 2)) ** L / math.factorial(L // 2) ** 2
        )
        for k in [(0, 0, 1), (1, 2, 3), (100, 1, 0)]:
            result = saxs(L, k, cones=cones)
            assert result["rank"] == math.comb(L + 2, 2)
            assert result["kappa"] < int(upper)
            if k == (100, 1, 0):
                projected_axis_length = 100 / mp.sqrt(10001)
                test_lower = (
                    mp.sqrt(math.comb(2 * L, L))
                    * (projected_axis_length / (2 * float(tilts[-1]))) ** L
                )
                assert result["kappa"] >= test_lower
            rows.append(
                (
                    L,
                    len(cones),
                    str(k),
                    " ".join(map(str, tilts)),
                    result["count"],
                    result["rank"],
                    mp.nstr(result["kappa"], 18),
                    upper,
                )
            )
    save(
        "saxs_two_mounts.csv",
        "L series frequency cos_beta eligible_planes rank kappa uniform_upper",
        rows,
    )


if __name__ == "__main__":
    pure()
    texture_bounds()
    exceptional_schedules()
    two_mounts()
