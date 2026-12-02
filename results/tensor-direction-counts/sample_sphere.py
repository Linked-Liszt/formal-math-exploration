"""Screen grid directions; publish the exact rank and 70-digit-SVD value at the worst candidate."""

from itertools import product
import numpy as np
from generate import save, mp, Q
from schedules import AXES, W, project, dot
from reference.saxs import saxs


def sampled(L, axes, ob):
    rings = [(a, Q(1, dot(a, a)) if ob else 0) for a in axes]
    A = np.array(axes, dtype=float)
    worst = (0, None)
    points = set()
    for i, x, y in product(range(3), range(-16, 17), range(-16, 17)):
        k = [x, y]
        k.insert(i, 16)
        points.add(project(k))
    for kt in sorted(points):
        k = np.asarray(kt) / np.linalg.norm(kt)
        p = np.cross(k, np.eye(3)[np.argmin(np.abs(k))])
        p /= np.linalg.norm(p)
        q = np.cross(k, p)
        n = np.cross(k, A)
        if ob:
            norm2 = np.sum(n * n, axis=1)
            ok = norm2 > 1 + 1e-12
            u = np.cross(n[ok], k)
            v = n[ok] * np.sqrt(norm2[ok] - 1)[:, None]
            rays = np.concatenate(
                (u + v, u - v, np.cross(n[np.abs(norm2 - 1) <= 1e-12], k))
            )
        else:
            if min(np.linalg.norm(n, axis=1)) < 1e-12:
                continue
            rays = n
        z = (rays @ p + 1j * (rays @ q)) ** 2 / np.sum(rays * rays, axis=1)
        z = np.unique(z.round(11))
        vals = np.linalg.svd(np.vander(z, L + 1), compute_uv=False)
        cond = vals[0] / vals[-1]
        if cond > worst[0]:
            worst = (cond, kt)
    k = worst[1]
    result = saxs(L, k, cones=rings)
    return (
        L,
        "oblique" if ob else "ordinary",
        len(points),
        str(k),
        result["count"],
        result["rank"],
        mp.nstr(result["kappa"], 18),
    )


if __name__ == "__main__":
    rows = []
    for L in (2, 4, 6, 8, 10, 12):
        rows += [sampled(L, AXES[: L + 3], False), sampled(L, W[: L // 2 + 2], True)]
    rows.append(sampled(2, [(2, 0, 0), (0, 2, 0), (0, 0, 2)], True))
    rows[-1] = (2, "60deg_orthogonal", *rows[-1][2:])
    save("saxs_grid.csv", "L scan grid_size frequency eligible_planes rank kappa", rows)
