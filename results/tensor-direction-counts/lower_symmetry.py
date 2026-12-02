"""Nested low-index witnesses for the other proper cubic and sixfold groups."""

from itertools import product
from math import gcd
from sympy import Matrix
from generate import independent, dimension, exact_rank, gram, ETA, extremes, mp, save


def tables():
    out = []
    for group in ("T", "C6"):
        H = []
        options = sorted(
            (h for h in product(range(7), repeat=3) if gcd(*h) == 1),
            key=lambda h: (max(h), sum(x * x for x in h), h),
        )
        dims = [dimension(l, group) for l in range(0, 49, 2)]
        rows = [[] for _ in dims]
        for h in options:
            cand = []
            for i, d in enumerate(dims):
                e = independent(2 * i, [h], group)
                if len(H) < d and exact_rank(Matrix.vstack(*rows[i], e)) < len(H) + 1:
                    break
                cand.append(e)
            else:
                for accum, e in zip(rows, cand):
                    accum.append(e)
                H.append(h)
                if len(H) == max(dims):
                    break
        assert len(H) == max(dims)
        matrices = [gram(2 * i, H, H, group, ETA) for i in range(25)]
        for i, G in enumerate(matrices):
            E = Matrix.vstack(*rows[i])
            assert exact_rank(G.row_join(E)) == exact_rank(G) == dims[i]
        for k in range(25):
            n = max(dims[: k + 1])
            lim = []
            for i in range(k + 1):
                G = matrices[i][:n, :n]
                assert exact_rank(G) == dims[i]
                if dims[i]:
                    lim.append(extremes(G, dims[i]))
            with mp.workdps(70):
                cond = max(x[1] for x in lim) / min(x[0] for x in lim)
            out.append(
                (
                    group,
                    2 * k,
                    dims[k],
                    n,
                    " ".join("(%d,%d,%d)" % h for h in H[:n]),
                    mp.nstr(cond, 18),
                )
            )
    save("texture_lower_symmetry.csv", "group L invariant_dim n reflections kappa", out)


if __name__ == "__main__":
    tables()
