"""Exact certificates; Python 3.9+, standard library, under 100 MB.

--rational replays all ranks over Q (about 11 seconds).
--catalog prints the complete support table.
--witness checks the displayed phase-retrieval twins alone.
"""

from collections import defaultdict
from itertools import combinations, combinations_with_replacement, product
from fractions import Fraction as F
import sys
import random

P = 65537
RATIONAL = "--rational" in sys.argv


def reduce_scalar(a):
    return a if RATIONAL else a % P


def inverse(a):
    return F(1, a) if RATIONAL else pow(a, -1, P)


def moves(n, s):
    for sign in (1, -1):
        for a in range(n):
            yield tuple((a + sign * i) % n for i in s)


def canonical(n, s):
    return min(tuple(sorted(t)) for t in moves(n, s))


def bins(n, s):
    b = [[] for _ in range(n // 2 + 1)]
    for i, j in combinations_with_replacement(range(len(s)), 2):
        d = s[j] - s[i]
        b[min(d, n - d)].append((i, j))
    return b


def null(rows, width):
    basis = {}
    for row in rows:
        v = [reduce_scalar(e) for e in row]
        for i in range(width):
            if not v[i]:
                continue
            if i not in basis:
                c = inverse(v[i])
                basis[i] = [reduce_scalar(a * c) for a in v]
                break
            c = v[i]
            v = [reduce_scalar(a - c * b) for a, b in zip(v, basis[i])]
    ker = []
    for j in range(width):
        if j in basis:
            continue
        v = [0] * width
        v[j] = 1
        for i in sorted(basis, reverse=True):
            v[i] = reduce_scalar(-sum(a * b for a, b in zip(v, basis[i])))
        ker.append(v)
    return ker


def jac(b, x):
    rows = []
    for edges in b:
        row = [0] * len(x)
        for i, j in edges:
            row[i] += x[j]
            row[j] += x[i]
        rows.append(row)
    return rows


def value(b, x):
    return [reduce_scalar(sum(x[i] * x[j] for i, j in edges)) for edges in b]


def projective_bound(b, ker, data, count):
    r = len(ker)
    if not r:
        return True
    # Coefficients in the quadratic monomial basis by polarization.
    squares = [value(b, v) for v in ker]
    cols = []
    pairs = list(combinations_with_replacement(range(r), 2))
    for i, j in pairs:
        col = squares[i]
        if i != j:
            uv = value(b, [a + c for a, c in zip(ker[i], ker[j])])
            col = [z - a - c for z, a, c in zip(uv, squares[i], squares[j])]
        cols.append(
            [reduce_scalar(data[0] * z - col[0] * w) for z, w in zip(col, data)]
        )
    return hilbert_bound(cols, r, count)


def hilbert_bound(cols, r, count):
    pairs = list(combinations_with_replacement(range(r), 2))
    # A low degree Hilbert value can be propagated if <= degree (Macaulay),
    # but use only the elementary point-separation bound here.
    for d in range(max(2, count), max(2, count) + 4):
        mons = list(combinations_with_replacement(range(r), d))
        if len(mons) > 800:
            return False
        indices = {m: i for i, m in enumerate(mons)}

        def rows():
            for u in combinations_with_replacement(range(r), d - 2):
                dest = [indices[tuple(sorted(u + m))] for m in pairs]
                for q in zip(*cols):
                    row = [0] * len(mons)
                    for i, a in zip(dest, q):
                        row[i] = a
                    yield row

        if len(null(rows(), len(mons))) <= count:
            return True
    return False


def classify(n, k):
    reps = sorted({canonical(n, s) for s in combinations(range(n), k)})
    rows = {s: bins(n, s) for s in reps}
    counts = {s: tuple(map(len, b)) for s, b in rows.items()}
    groups = defaultdict(list)
    for s, c in counts.items():
        groups[c].append(s)
    eligible = [s for s, c in counts.items() if sum(bool(i) for i in c) > k]
    unresolved = []
    for s in eligible:
        b = rows[s]
        rng = random.Random(100 * n + k)
        x = [rng.randrange(1, P) for _ in s]
        J = jac(b, x)
        assert not null(J, k)
        data = value(b, x)
        assert data[0]
        normals = null(zip(*J), len(b))
        for t in eligible:
            if [bool(c) for c in counts[s]] != [bool(c) for c in counts[t]]:
                continue
            bt = rows[t]
            equations = []
            for normal in normals:
                for i in range(k):
                    equations.append(
                        [
                            sum(h * a for h, a in zip(normal, col))
                            for col in zip(*jac(bt, [int(i == j) for j in range(k)]))
                        ]
                    )
            ker = null(equations, k)
            count = sum(set(v) == set(s) for v in moves(n, s)) if t == s else 0
            if not projective_bound(bt, ker, data, count):
                unresolved.append((s, t, len(ker), count))
    return groups, eligible, unresolved


def oriented(n, s):
    b = [[] for _ in range(n)]
    for i, a in enumerate(s):
        for j, c in enumerate(s):
            b[(a - c) % n].append((i, j))
    return b


def bilinear(b, x, z):
    return [reduce_scalar(sum(x[i] * z[j] for i, j in edges)) for edges in b]


def complex_table(n, eligible):
    failed = []
    for s in eligible:
        k = len(s)
        b = oriented(n, s)
        rng = random.Random(100 * n + k)
        x, z = [[rng.randrange(1, P) for _ in s] for _ in range(2)]
        eye = [tuple(int(i == j) for j in range(k)) for i in range(k)]
        deriv = [bilinear(b, e, z) for e in eye] + [bilinear(b, x, e) for e in eye]
        normals = null(deriv, n)
        if (n, s) == RESCALE:
            assert n - len(normals) == 2 * k - 2
            continue
        assert n - len(normals) == 2 * k - 1
        data = bilinear(b, x, z)
        assert data[0]
        for t in eligible:
            bt = oriented(n, t)
            if list(map(bool, b)) != list(map(bool, bt)):
                continue
            left, right = [], []
            for h in normals:
                mat = [[0] * k for _ in range(k)]
                for c, edges in zip(h, bt):
                    for i, j in edges:
                        mat[i][j] = c
                right.extend(mat)
                left.extend(zip(*mat))
            U, V = null(left, k), null(right, k)
            count = sum(set(v) == set(s) for v in moves(n, s)) if s == t else 0
            if U and V and not segre_bound(bt, U, V, data, count):
                failed.append((s, t, len(U), len(V), count))
    return failed


def segre_bound(b, U, V, data, count):
    # Coordinates w_ij=u_i*v_j in the Segre embedding.
    cols = [bilinear(b, u, v) for u in U for v in V]
    linear = [
        [reduce_scalar(data[0] * a - d * c[0]) for a, c in zip(row, cols)]
        for d, row in zip(data, zip(*cols))
    ]
    ker = null(linear, len(cols))
    if not ker:
        return True
    if len(ker) == 1 and count >= 1:
        return True
    minors = [
        (i * len(V) + j, h * len(V) + l, i * len(V) + l, h * len(V) + j)
        for i, h in combinations(range(len(U)), 2)
        for j, l in combinations(range(len(V)), 2)
    ]

    def quad(w):
        return [w[a] * w[b] - w[c] * w[d] for a, b, c, d in minors]

    r = len(ker)
    squares = [quad(w) for w in ker]
    qcols = []
    for i, j in combinations_with_replacement(range(r), 2):
        col = squares[i]
        if i != j:
            val = quad([a + c for a, c in zip(ker[i], ker[j])])
            col = [v - a - c for v, a, c in zip(val, squares[i], squares[j])]
        qcols.append(col)
    return hilbert_bound(qcols, r, count)


def regular_twins(n, s, b, hermitian=False):
    """For lag count = k, find two regular points giving overlapping real charts."""
    k = len(s)

    def regular(x):
        if null(jac(b, x), k):
            return False
        if not hermitian:
            return True
        # At real weights the imaginary variations affect only imaginary lags.
        skew = []
        for edges in oriented(n, s):
            row = [0] * k
            for i, j in edges:
                row[i] += x[j]
                row[j] -= x[i]
            skew.append(row)
        return len(null(skew, k)) == 1

    seen = defaultdict(list)
    perms = [tuple(s.index(i) for i in t) for t in moves(n, s) if set(t) == set(s)]
    for x in product((0, 1, 2, -1, 3), repeat=k):
        if sum(x) <= 0 or x != min(tuple(x[i] for i in p) for p in perms):
            continue
        f = tuple(sum(x[i] * x[j] for i, j in edges) for edges in b)
        if f in seen and regular(x):
            for old in seen[f]:
                if regular(old):
                    return old, x
        seen[f].append(x)
    raise AssertionError((n, s))


def pat(x):
    n = len(x)
    return [sum(x[i] * x[(i + h) % n] for i in range(n)) for h in range(n)]


def check_twin(n, s, x, y):
    assert tuple(i for i, a in enumerate(x) if a) == s
    assert tuple(i for i, a in enumerate(y) if a) == s
    assert pat(x) == pat(y)
    assert all(
        any(y[i] != sign * x[j] for i, j in enumerate(m))
        for m in moves(n, range(n))
        for sign in (1, -1)
    )


REFLECT = {
    (10, (0, 1, 2, 5, 7)): 1,
    (10, (0, 1, 3, 5, 6)): 3,
    (12, (0, 1, 2, 6, 8)): 1,
    (12, (0, 1, 2, 4, 6, 8)): 1,
}
FILTER = (12, (0, 1, 3, 4, 6, 9))
RESCALE = (12, (0, 1, 3, 6, 7, 9))
EXCEPTIONS = set(REFLECT) | {FILTER, RESCALE}


def gaussian_six():
    # Exact ordered Hermitian autocorrelation in Z[i], real/imaginary pairs.
    def hermitian(x):
        result = []
        for h in range(6):
            re = im = 0
            for j, (a, b) in enumerate(x):
                c, d = x[(j + h) % 6]
                re += a * c + b * d
                im += b * c - a * d
            result.append((re, im))
        return result

    x = [(3, 0), (10, 0), (0, 0), (0, 4), (0, 0), (0, 0)]
    y = [(6, 0), (5, 0), (0, 0), (0, 8), (0, 0), (0, 0)]
    assert hermitian(x) == hermitian(y)
    assert all(a * a + b * b != 36 for a, b in x)


def examples():
    gaussian_six()
    for (n, s), pivot in REFLECT.items():
        x = [0] * n
        for i, j in enumerate(s):
            x[j] = 2 * (i + 1)
        sums = [F(a + x[(i + n // 2) % n], 2) for i, a in enumerate(x)]
        y = [a - sums[i] + sums[(2 * pivot - i) % n] for i, a in enumerate(x)]
        check_twin(n, s, x, y)
        if (n, s) == (10, (0, 1, 2, 5, 7)):
            assert [y[i] for i in s] == [5, 4, 3, 11, 7]
            assert pat(x) == [220, 32, 92, 68, 72, 152, 72, 68, 92, 32]
            assert pat(x) != pat([a + int(i == 0) for i, a in enumerate(y)])
    # B=(2,4,0,0), B'=(4,2,0,0), A=(1,3,5,6).
    n, s = FILTER
    x = [0] * n
    for i, j in enumerate(s):
        x[j] = i + 1
    y = x.copy()
    for j, a in zip(s, (2, 4, 3, 2, 7, 3)):
        y[j] = a
    check_twin(n, s, x, y)
    # Differences u=(3,10,4); length of the two leaves is five.
    n, s = RESCALE
    x, y = [0] * n, [0] * n
    for j, h, u, v in zip((0, 1, 3), (21, 32, 40), (3, 10, 4), (6, 5, 8)):
        x[j], x[j + 6] = F(h + u, 2), F(h - u, 2)
        y[j], y[j + 6] = F(h + v, 2), F(h - v, 2)
    check_twin(n, s, x, y)


def tv():
    # Sampled cosines times two as a+b*sqrt(2). Only integer pairs needed.
    cos2 = [(2, 0), (0, 1), (0, 0), (0, -1), (-2, 0), (0, -1), (0, 0), (0, 1)]

    def sub(v, w):
        return (v[0] - w[0], v[1] - w[1])

    def mul(v, w):
        a, b = v
        c, d = w
        return (a * c + 2 * b * d, a * d + b * c)

    def positive(v):
        a, b = v
        if a >= 0 and b >= 0:
            return bool(a or b)
        if a < 0 and b < 0:
            return False
        return a * a > 2 * b * b if a >= 0 else 2 * b * b > a * a

    # K=(1+cos)^2/4, stored with common denominator 16.
    K = [mul((2 + a, b), (2 + a, b)) for a, b in cos2]
    for d in (3, 4):
        for opp in (False, True):
            den = sub(K[0], K[d]) if opp else (16, 0)
            for j in range(8):
                q = (
                    sub(K[j], K[(j - d) % 8])
                    if opp
                    else sub(
                        den, mul(sub((2, 0), cos2[j]), sub((2, 0), cos2[(j - d) % 8]))
                    )
                )
                if j in (0, d):
                    assert q == tuple((-1 if opp and j == d else 1) * a for a in den)
                else:
                    assert positive(sub(den, q)) and positive(sub(den, (-q[0], -q[1])))
    for k in range(-2, 3):
        assert all(
            sum((-1) ** j * cos2[(k * j - shift) % 8][c] for j in range(8)) == 0
            for shift in (0, 2)
            for c in (0, 1)
        )


def paving():
    """Strict bounds via Sylvester's criterion and all 35 triples."""
    upper = [
        [
            (3793578, 0),
            (3778963, 0),
            (3766695, 0),
            (3725147, 0),
            (3334762, 0),
            (3748818, 0),
        ],
        [
            (1578769, 3077462),
            (-670983, 3924584),
            (1905231, -2736478),
            (2079530, -3119182),
            (-3063710, -1745628),
        ],
        [(1546594, 3155082), (1639818, 3107650), (-3778957, 6679), (1679498, -3023667)],
        [(-3063692, 1728164), (2198405, 3007271), (1913120, 2730969)],
        [(2222924, 3040813), (-3453558, -1981292)],
        [(2104359, 3156425)],
    ]
    a = [[(0, 0) for _ in range(7)] for _ in range(7)]
    for i, row in enumerate(upper):
        for j, (r, h) in enumerate(row, i + 1):
            a[i][j], a[j][i] = (r, h), (r, -h)

    def det(indices, bound, sign):
        from functools import cache

        @cache
        def expand(cols):
            if not cols:
                return 1, 0
            i = indices[len(indices) - len(cols)]
            real = imag = 0
            for p, j in enumerate(cols):
                r, h = a[i][j]
                r, h = sign * r + bound * (i == j), sign * h
                u, v = expand(cols[:p] + cols[p + 1 :])
                real += (-1) ** p * (r * u - h * v)
                imag += (-1) ** p * (r * v + h * u)
            return real, imag

        r, h = expand(indices)
        assert h == 0
        return r

    for k in range(1, 8):
        for sign in (-1, 1):
            assert det(tuple(range(k)), 10**7, sign) > 0
    for triple in combinations(range(7), 3):
        assert any(det(triple, 6871841, sign) < 0 for sign in (-1, 1))


def main():
    examples()
    if "--witness" in sys.argv:
        print("Exact periodic twin checks passed.")
        return
    paving()
    tv()
    catalog = "--catalog" in sys.argv
    if catalog:
        print(
            "| N | k | Folded multiplicities, starting at 0 | Representatives and same-support verdict |"
        )
        print("|---:|---:|---|---|")
    for n in range(4, 13):
        for k in range(1, n // 2 + 1):
            g, eligible, u = classify(n, k)
            pending = {(s, t) for s, t, _, _ in u}
            assert all((t, s) not in pending for s, t in pending if s != t)
            bad = {s for s, t in pending if s == t}
            assert bad == {s for m, s in EXCEPTIONS if m == n and len(s) == k}
            zfail = complex_table(n, eligible)
            zpending = {(s, t) for s, t, _, _, _ in zfail}
            assert all((t, s) not in zpending for s, t in zpending if s != t)
            zbad = {s for s, t in zpending if s == t}
            if n == 12 and k == 6:
                zbad.add(RESCALE[1])
            assert zbad == {
                s
                for m, s in EXCEPTIONS
                if m == n and len(s) == k and (m, s) != (12, (0, 1, 2, 4, 6, 8))
            }
            for c, reps in sorted(g.items()):
                verdicts = []
                for s in reps:
                    bins_used = sum(map(bool, c))
                    if k <= 2:
                        verdict = "unique"
                    elif bins_used < k:
                        verdict = "positive-dimensional"
                    elif bins_used == k:
                        regular_twins(n, s, bins(n, s))
                        verdict = "regular twins"
                    else:
                        verdict = "generic twins" if s in bad else "unique"
                    lag_dim = 2 * bins_used - 1 - int(n % 2 == 0 and bool(c[-1]))
                    if lag_dim < 2 * k - 1 or (n, s) == RESCALE:
                        complex_verdict = "positive-dimensional"
                    elif k >= 3 and bins_used == k:
                        regular_twins(n, s, bins(n, s), True)
                        complex_verdict = "regular twins"
                    else:
                        complex_verdict = "generic twins" if s in zbad else "unique"
                    verdict += " / " + complex_verdict
                    verdicts.append("{" + ",".join(map(str, s)) + "} " + verdict)
                if catalog:
                    print(
                        "|",
                        n,
                        "|",
                        k,
                        "|",
                        ",".join(map(str, c)),
                        "|",
                        " · ".join(verdicts),
                        "|",
                    )
                assert len(reps) == 1 or all(s in eligible for s in reps)
            if not catalog:
                pairs = sum(len(v) * (len(v) - 1) // 2 for v in g.values())
                print(
                    n,
                    k,
                    sum(map(len, g.values())),
                    len(eligible),
                    pairs,
                    len(bad),
                    len(zbad),
                )
    if not catalog:
        print(
            "Periodic ranks, real witnesses and Fourier TV and paving certificates passed."
        )


if __name__ == "__main__":
    main()
