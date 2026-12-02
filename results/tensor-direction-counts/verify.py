"""Run reference tests, independent exact plane restriction ranks, then regenerate CSVs."""

import ast, csv, math, sys, unittest
from pathlib import Path
import sympy as s
from reference import test_counts
from schedules import AXES, W
from generate import saxs_tables, texture_tables

root = Path(__file__).resolve().parent
t = s.symbols("t")


def second_rank(L, k, axes, offsets):
    # Coordinates u=u0+t*u1 in the beam pencil. Independently build the
    # coordinate ring of its real directions. Reduce each homogeneous
    # polynomial's meridional restriction modulo the defining polynomial.
    z = s.Matrix(k)
    j = next(i for i, x in enumerate(z) if x)
    B = []
    for i in range(3):
        if i != j:
            v = s.eye(3)[:, i] * z[j] - s.eye(3)[:, j] * z[i]
            B.append(v)
    u = B[0] + t * B[1]
    F = s.Poly(1, t, domain=s.QQ)
    infty = False
    for a, offset in zip(map(s.Matrix, axes), offsets):
        f = s.Poly(
            a.dot(u) ** 2 - offset * u.dot(u) if offset else a.dot(u), t, domain=s.QQ
        )
        if f.is_zero:
            return math.comb(L + 2, 2)
        if f.degree() < (2 if offset else 1):
            infty = True
        if f.degree() == 2 and s.discriminant(f.as_expr(), t) < 0:
            continue
        F = F.lcm(f.sqf_part())
    rank = 0
    for d in range(L + 1):
        cols = []
        for j in range(d + 1):
            rem = s.rem(s.Poly(t**j, t, domain=s.QQ), F)
            cols.append(
                [rem.nth(i) for i in range(F.degree())]
                + ([int(j == d)] if infty else [])
            )
        rank += s.Matrix(cols).to_DM().rank() if cols[0] else 0
    return rank


def main():
    suite = unittest.defaultTestLoader.loadTestsFromModule(test_counts)
    assert unittest.TextTestRunner().run(suite).wasSuccessful()
    for row in csv.DictReader((root / "saxs_schedules.csv").open()):
        L = int(row["L"])
        k = ast.literal_eval(row["frequency"])
        n = int(row["series"])
        ob = row["scan"] == "oblique"
        assert second_rank(L, k, (W if ob else AXES)[:n], [int(ob)] * n) == int(
            row["rank"]
        )
    for row in csv.DictReader((root / "saxs_two_mounts.csv").open()):
        cs = [s.Rational(c) ** 2 for c in row["cos_beta"].split()]
        axes = [(1, 0, 0)] * len(cs) + [(0, 1, 0)] * len(cs)
        assert second_rank(
            int(row["L"]), ast.literal_eval(row["frequency"]), axes, cs + cs
        ) == int(row["rank"])
    # Compare the full rectangular sampled restriction matrix at every multiplicity.
    for row in csv.DictReader((root / "saxs_ranks.csv").open()):
        L, m = int(row["L"]), int(row["eligible_planes"])
        # Direction vectors (1,j,0) in the detector meridian, plus z. On a
        # detector circle, L+1 distinct latitudes interpolate every z coefficient.
        r = sum(
            s.Matrix([[i**j for j in range(d + 1)] for i in range(m)]).to_DM().rank()
            for d in range(L + 1)
        )
        assert r == int(row["rank"])
    sys.argv.append("--check")
    saxs_tables()
    texture_tables()
    from lower_symmetry import tables

    tables()
    from supplementary import pure, texture_bounds, exceptional_schedules, two_mounts

    pure()
    texture_bounds()
    exceptional_schedules()
    two_mounts()
    from orthogonal60 import certificate

    certificate()
    if "--full" in sys.argv:
        import runpy

        for name in ("sample_sphere.py", "frame_bound.py"):
            runpy.run_path(str(root / name), run_name="__main__")
    print("All ranks, minimal sets and tabulated spectra reproduced.")


if __name__ == "__main__":
    main()
