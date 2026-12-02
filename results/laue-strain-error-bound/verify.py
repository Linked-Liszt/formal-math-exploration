"""Exact rational Laue certificates and optional floating-point benchmark (<200 MB)."""
import argparse
from fractions import Fraction
import json
from math import isqrt, sqrt
from random import Random
from statistics import median


IDENTITY = [1, 0, 0, 0, 1, 0, 0, 0, 1]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def spots(n):
    lines = [[i*n, j*n, 1] for i in (1, -1) for j in (1, -1)]
    return [(h, h, Fraction(1, dot(h, h))) for h in lines]


def image(matrix, h):
    return [dot(matrix[i:i+3], h) for i in (0, 3, 6)]


def projected_inner(u, v, q):
    return dot(u, v) - Fraction(dot(u, q) * dot(v, q), dot(q, q))


def restricted_grams(data, fit):
    """Return free indices and the two 8x8 Gram matrices in their common basis."""
    a = list(map(Fraction, fit))
    if len(a) != 9 or not any(a):
        raise ValueError("supply a nonzero row-major fit with nine entries")
    pivot = max(range(9), key=lambda i: (abs(a[i]), i))
    free = [j for j in range(9) if j != pivot]
    cols = [[-a[j]/a[pivot] if i == pivot else Fraction(i == j) for i in range(9)]
            for j in free]
    metric = [[dot(x, y) for y in cols] for x in cols]
    gram = [[Fraction(0) for _ in cols] for _ in cols]
    for h, q, w in data:
        h, q, w = list(map(Fraction, h)), list(map(Fraction, q)), Fraction(w)
        if len(h) != 3 or len(q) != 3 or not any(h) or not any(q) or w <= 0:
            raise ValueError("each spot needs nonzero h and q triples and a positive weight")
        images = [image(col, h) for col in cols]
        for i, u in enumerate(images):
            for j, v in enumerate(images):
                gram[i][j] += w * projected_inner(u, v, q)
    return free, gram, metric


class NonpositivePivot(ValueError):
    """The proposed strict lower bound did not pass."""


def factor(gram, metric, s):
    m = [[a - s**2 * b for a, b in zip(row, ref, strict=True)]
         for row, ref in zip(gram, metric, strict=True)]
    lower = [[Fraction(i == j) for j in range(8)] for i in range(8)]
    pivots = []
    for j in range(8):
        pivot = m[j][j] - sum(lower[j][k]**2 * pivots[k] for k in range(j))
        if pivot <= 0:
            raise NonpositivePivot(f"nonpositive LDL pivot at column {j} for s={s}")
        pivots.append(pivot)
        for i in range(j+1, 8):
            previous = sum(lower[i][k] * lower[j][k] * pivots[k] for k in range(j))
            lower[i][j] = (m[i][j] - previous) / pivot
    for i in range(8):
        for j in range(8):
            assert m[i][j] == sum(lower[i][k]*pivots[k]*lower[j][k] for k in range(8))
    return lower, pivots


def certificate(data, fit, s=None):
    """Supply rational h, q, w and a rational fit line. Optional strict bound s."""
    free, gram, metric = restricted_grams(data, fit)
    if s is None:
        factor(gram, metric, Fraction(0))  # Reject singular complement before halving.
        s = Fraction(1)
        while True:
            try:
                lower, pivots = factor(gram, metric, s)
                break
            except NonpositivePivot:
                s /= 2
    else:
        s = Fraction(s)
        if s <= 0:
            raise ValueError("s must be positive")
        lower, pivots = factor(gram, metric, s)
    return {"s": s, "free": free, "L": lower, "p": pivots}


def sqrt_upper(value, bits=64):
    """Least multiple of 2^-bits above or equal to the exact square root."""
    scaled = value * (1 << (2*bits))
    floor = isqrt(scaled.numerator // scaled.denominator)
    return Fraction(floor + (floor**2 < scaled), 1 << bits)


def error_bar(data, fit, sin_caps, s=None):
    """Certified general-fit sine bound, including upward rounding of radicals."""
    data = tuple(data)
    fit = tuple(fit)
    result = certificate(data, fit, s)
    a = list(map(Fraction, fit))
    eps_sq = Fraction(0)
    residual_sq = Fraction(0)
    for (h, q, w), cap in zip(data, sin_caps, strict=True):
        h, q, w = list(map(Fraction, h)), list(map(Fraction, q)), Fraction(w)
        cap = Fraction(cap)
        if not 0 <= cap <= 1:
            raise ValueError("sine caps must lie in [0,1]")
        eps_sq += w * dot(h, h) * cap**2
        v = image(a, h)
        residual_sq += w * projected_inner(v, v, q)
    residual_sq /= dot(a, a)
    bound = (sqrt_upper(eps_sq) + sqrt_upper(residual_sq)) / result["s"]
    result.update(epsilon_squared=eps_sq, fit_residual_squared=residual_sq,
                  projective_sine_upper=min(Fraction(1), bound))
    return result


def exact_checks():
    rng = Random(20261128)
    for n, s in [(1, Fraction(1, 2)), (10, Fraction(1, 20))]:
        data = spots(n)
        certified = certificate(data, IDENTITY, s)
        print(f"n={n}, s={s}, all eight pivots positive")
        assert certificate([(h, [-7*x for x in q], w) for h, q, w in data],
                           [-3*x for x in IDENTITY], s) == certified
        bar = error_bar(data, IDENTITY, [Fraction(1, 1024)]*4, s)
        assert bar["fit_residual_squared"] == 0
        assert bar["projective_sine_upper"] == Fraction(2, 1024)/s
        # Noiseless fitted lines, many distinct possible true deformations and exact angular caps.
        for _ in range(32):
            a = [50*u + rng.randint(-3, 3) for u in IDENTITY]
            sine_sq = 1 - Fraction(dot(a, IDENTITY)**2, dot(a, a)*3)
            budget_sq = 0
            for h, q, w in data:
                v = image(a, h)
                budget_sq += w * dot(h, h) * projected_inner(v, v, q) / dot(v, v)
            assert s**2 * sine_sq <= budget_sq
        # Off-minimum fit with nonzero residual; compare the two-radical RHS exactly.
        fit = [101, 1, 0, 0, 99, -2, 0, 0, 100]
        t = certificate(data, fit)["s"]
        fit_sq = sum(w*projected_inner(image(fit,h),image(fit,h),q) for h,q,w in data)/dot(fit,fit)
        true_sin_sq = 1 - Fraction(dot(a,fit)**2, dot(a,a)*dot(fit,fit))
        diff = t**2 * true_sin_sq - budget_sq - fit_sq
        assert diff <= 0 or diff**2 <= 4*budget_sq*fit_sq
    for data, threshold in [(spots(1), 3), (spots(1)[:3], None)]:
        try:
            certificate(data, IDENTITY, threshold)
        except NonpositivePivot:
            continue
        raise AssertionError("a failing certificate was accepted")


def benchmark():
    import numpy as np
    rng = np.random.default_rng(20261128)
    stats = [[], []]
    for _ in range(1200):
        while True:
            h = rng.integers(-3, 4, (8, 3))
            if np.all(np.linalg.norm(h, axis=1) > 0):
                break
        a = np.eye(3) + rng.normal(0, .09, (3, 3))
        a /= np.linalg.norm(a)
        v = h @ a.T
        v /= np.linalg.norm(v, axis=1)[:, None]
        q = v + rng.normal(0, 2e-4, (8, 3))
        q /= np.linalg.norm(q, axis=1)[:, None]
        w = rng.uniform(.5, 2, 8)
        projector = np.eye(3) - q[:, :, None] * q[:, None, :]
        residual = (np.sqrt(w)[:, None, None, None] * projector[:, :, :, None]
                    * h[:, None, None, :]).reshape(-1, 9)
        _, _, rows = np.linalg.svd(residual, full_matrices=False)
        epsilon = np.linalg.norm(np.sqrt(w) * np.linalg.norm(h, axis=1)
                                 * np.linalg.norm(np.cross(q, v), axis=1))
        for index, b in enumerate((rows[-1], rows[-1] + rng.normal(0, 5e-5, 9))):
            b = b / np.linalg.norm(b)
            basis = np.linalg.qr(b[:, None], mode="complete")[0][:, 1:]
            s = np.linalg.svd(residual @ basis, compute_uv=False)[-1]
            bound = (epsilon + (np.linalg.norm(residual @ b) if index else 0)) / s
            actual = np.linalg.norm(a.ravel() - np.dot(a.ravel(), b) * b)
            assert actual <= bound + 1e-12
            stats[index].append(bound / actual)
    for name, values in zip(("minimum", "perturbed"), stats):
        print(name, len(values), "min/median/max", min(values), median(values), max(values))


def certified_benchmark():
    """Rational instrument and fit, common a-priori cap, exact inequality per trial."""
    import numpy as np
    rng = Random(28112026)
    ratios = []
    for _ in range(1200):
        a = [1000*u + rng.randint(-90, 90) for u in IDENTITY]
        data = []
        while len(data) < 8:
            h = [rng.randint(-3, 3) for _ in range(3)]
            if not any(h):
                continue
            v = image(a, h)
            amp = max(map(abs, v))
            q = [8192*c + rng.randint(-amp, amp) for c in v]
            data.append((h, q, rng.randint(1, 4)))
        blocks = []
        for h, q, w in data:
            unit = q / np.linalg.norm(q)
            blocks.append(sqrt(w) * np.kron(np.eye(3)-np.outer(unit, unit), [h]))
        residual = np.vstack(blocks)
        fit_float = np.linalg.svd(residual, full_matrices=False)[2][-1]
        fit = [round(float(c)*10**8) for c in fit_float]
        basis = np.linalg.qr(np.array(fit, dtype=float)[:, None], mode="complete")[0][:, 1:]
        estimate = np.linalg.svd(residual @ basis, compute_uv=False)[-1]
        s = Fraction(int(.99*estimate*10**8), 10**8)
        certificate(data, fit, s)
        sine_sq = 1 - Fraction(dot(a, fit)**2, dot(a, a)*dot(fit, fit))
        eps_sq = sum(w*dot(h,h) for h,q,w in data) * Fraction(3, 8192**2)
        residual_sq = sum(w*projected_inner(image(fit,h),image(fit,h),q)
                          for h,q,w in data) / dot(fit,fit)
        for h,q,w in data:
            v = image(a,h)
            assert projected_inner(v,v,q) <= Fraction(3,8192**2) * dot(v,v)
        diff = s**2 * sine_sq - eps_sq - residual_sq
        assert diff <= 0 or diff**2 <= 4*eps_sq*residual_sq
        ratios.append((sqrt(eps_sq)+sqrt(residual_sq))/(float(s)*sqrt(sine_sq)))
    print("certified", len(ratios), "min/median/max", min(ratios), median(ratios), max(ratios))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--benchmark", action="store_true")
    parser.add_argument("--data", help='JSON with spots [[h,q,w],...], fit (9 entries), optional s')
    args = parser.parse_args()
    if args.data:
        with open(args.data) as f:
            obj = json.load(f, parse_float=Fraction)
        if "sin_caps" in obj:
            result = error_bar(obj["spots"], obj["fit"], obj["sin_caps"], obj.get("s"))
        else:
            result = certificate(obj["spots"], obj["fit"], obj.get("s"))
        print(json.dumps(result, default=str))
    else:
        exact_checks()
    if args.benchmark:
        benchmark()
        certified_benchmark()
