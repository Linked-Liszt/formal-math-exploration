#!/usr/bin/env python3
"""verify_f1.py -- independent exact check for run F1 (results/five-floodlights/PROOF-f1.md, section 6).

It reads the subdivision tree written by cert_f1.c, rebuilds every box from the root box by the recorded
splits, and re-evaluates the label of every leaf with Python's unbounded integers (Lemma 5.1).  It shares no
code with cert_f1.c.  Standard library only.

  python3 verify_f1.py tree.bin            exact check of the whole tree (about 3 minutes, under 300 MB)
  python3 verify_f1.py tree.bin --spot N   in addition, N random pentagons are pushed through the tree and the
                                           five wedges of their leaf are tested for coverage on sample points
                                           (floating point; a test of the lemmas, not part of the proof)

The tree is not stored in the repository (about 12 MB).  To produce it, from the repository root:
  gcc -O2 -fopenmp -o .scratch/floodlights-f1/cert_f1 results/five-floodlights/cert_f1.c -lm
  lean/capped.sh -m 6G .scratch/floodlights-f1/cert_f1 7265 10000 3249 10000 90 12 .scratch/floodlights-f1/tree36.bin
"""
import sys, struct, time, math, random

TRI = [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4), (0, 3, 4), (1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4)]
PAIR = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
K_SPLIT, K_NONCONVEX, K_LONG, K_SYM, K_ANGLE, K_THIN, K_CHAIN, K_OPEN = 0, 1, 2, 3, 4, 5, 6, 9
NAMES = {1: "nonconvex", 2: "long edge", 3: "symmetry", 4: "small angle", 5: "thin", 6: "chain"}


def bounds(ctx, cu, ku, cw, kw, al, be):
    """Lower and upper bounds, valid at every point of the box, of F(u,w) = al*dot(u,w) + be*cross(u,w),
    where u = sum_m cu[m] V_m + ku and w = sum_m cw[m] V_m + kw.  Lemma 5.1, in integers.
    ctx = (cx, cy, rx, ry): twice the centre and twice the half-width of each vertex coordinate."""
    cx, cy, rx, ry = ctx
    ux = ku[0] + sum(cu[m] * cx[m] for m in range(5))
    uy = ku[1] + sum(cu[m] * cy[m] for m in range(5))
    wx = kw[0] + sum(cw[m] * cx[m] for m in range(5))
    wy = kw[1] + sum(cw[m] * cy[m] for m in range(5))
    centre = al * (ux * wx + uy * wy) + be * (ux * wy - uy * wx)
    first = 0
    for m in (2, 3, 4):
        if cu[m] == 0 and cw[m] == 0:
            continue
        # F(e_x, w) = al*wx + be*wy,  F(e_y, w) = al*wy - be*wx,  F(u, e_x) = al*ux - be*uy,  F(u, e_y) = al*uy + be*ux
        gx = cu[m] * (al * wx + be * wy) + cw[m] * (al * ux - be * uy)
        gy = cu[m] * (al * wy - be * wx) + cw[m] * (al * uy + be * ux)
        first += rx[m] * abs(gx) + ry[m] * abs(gy)
    off = 0
    dlo = 0
    dhi = 0
    for m in (2, 3, 4):
        for n in (2, 3, 4):
            cc = cu[m] * cw[n]
            if cc == 0:
                continue
            if m == n:
                d = cc * al * (rx[m] * rx[m] + ry[m] * ry[m])
                if d > 0:
                    dhi += d
                else:
                    dlo += d
            else:
                off += abs(cc) * (abs(al) * (rx[m] * rx[n] + ry[m] * ry[n]) + abs(be) * (rx[m] * ry[n] + ry[m] * rx[n]))
    return centre - first - off + dlo, centre + first + off + dhi


def unit(m, sign=1):
    c = [0] * 5
    c[m % 5] = sign
    return c


def diff(a, b):
    """coefficients of V_a - V_b"""
    c = [0] * 5
    c[a % 5] += 1
    c[b % 5] -= 1
    return c


class Checker:
    def __init__(self, U, SD, Tn, Td, Hn, Hd):
        self.U, self.SD, self.Tn, self.Td, self.Hn, self.Hd = U, SD, Tn, Td, Hn, Hd
        # Tn/Td < tan(pi/5):  tan^2(pi/5) = 5 - 2 sqrt 5.   t^2 < 5 - 2 sqrt 5  <=>  20 < (5 - t^2)^2 and t^2 < 5.
        assert Tn > 0 and Td > 0 and Tn * Tn < 5 * Td * Td
        assert 20 * Td ** 4 < (5 * Td * Td - Tn * Tn) ** 2, "Tn/Td is not below tan(pi/5)"
        # Hn/Hd < tan(pi/10): tan^2(pi/10) = 1 - 2/sqrt 5.  h^2 < 1 - 2/sqrt 5  <=>  4/5 < (1 - h^2)^2 and h^2 < 1.
        assert Hn > 0 and Hd > 0 and Hn * Hn < Hd * Hd
        assert 4 * Hd ** 4 < 5 * (Hd * Hd - Hn * Hn) ** 2, "Hn/Hd is not below tan(pi/10)"

    def ctx(self, lo, hi):
        U = self.U
        cx = [0, 2 * U, lo[0] + hi[0], lo[2] + hi[2], lo[4] + hi[4]]
        cy = [0, 0, lo[1] + hi[1], lo[3] + hi[3], lo[5] + hi[5]]
        rx = [0, 0, hi[0] - lo[0], hi[2] - lo[2], hi[4] - lo[4]]
        ry = [0, 0, hi[1] - lo[1], hi[3] - lo[3], hi[5] - lo[5]]
        return cx, cy, rx, ry

    def junction(self, j, sg):
        """coefficients of SD * p_j, where p_j is the boundary point with parameter j + sg/SD"""
        SD = self.SD
        par = j * SD + sg
        m = par // SD          # floor
        s = par - m * SD       # 0 <= s < SD
        c = [0] * 5
        c[m % 5] += SD - s
        c[(m + 1) % 5] += s
        return c

    def chord(self, i, sg, which):
        """SD*(p_{i+2} - V_i) for which = 2,  SD*(p_{i+3} - V_i) for which = 3"""
        j = (i + which) % 5
        c = self.junction(j, sg[j])
        c[i] -= self.SD
        return c

    # ---- the labels ----
    def nonconvex(self, c, t):
        i, j, k = TRI[t]
        lo, hi = bounds(c, diff(j, i), (0, 0), diff(k, i), (0, 0), 0, 1)
        return hi <= 0

    def long_edge(self, c, m):
        if m not in (1, 2, 3, 4):
            return False
        e = diff(m + 1, m)
        lo, hi = bounds(c, e, (0, 0), e, (0, 0), 1, 0)
        return lo > 4 * self.U * self.U

    def small_angle(self, c, i):
        lo, hi = bounds(c, diff(i + 1, i), (0, 0), diff(i + 4, i), (0, 0), self.Tn, -self.Td)
        return lo >= 0

    def thin(self, c, t):
        a, b = PAIR[t]
        d = diff(b, a)
        dlo, dhi = bounds(c, d, (0, 0), d, (0, 0), self.Hn, 0)
        if dlo <= 0:
            return False
        for m in range(5):
            if m == a or m == b:
                continue
            lo, hi = bounds(c, d, (0, 0), diff(m, a), (0, 0), 0, 2 * self.Hd)
            if not (dlo + lo >= 0 and dlo - hi >= 0):
                return False
        return True

    def point_rule(self, c, sg, which, tri, O):
        """rule O (Lemma 3.6) for the chords V_m -> p_{m+which}, m in the triple; which = 2: all-A, 3: all-B"""
        T = TRI[tri]
        d = [self.chord(m, sg, which) for m in T]
        sign = 0
        for q in range(3):
            lo, hi = bounds(c, d[(q + 1) % 3], (0, 0), d[(q + 2) % 3], (0, 0), 0, 1)
            s = 1 if lo > 0 else (-1 if hi < 0 else 0)
            if s == 0 or (sign != 0 and s != sign):
                return False
            sign = s
        for q in range(3):
            lo, hi = bounds(c, d[q], (0, 0), unit(T[q], -1), O, 0, 1)   # cross(d_m, O - V_m)
            if which == 2 and lo < 0:
                return False
            if which == 3 and hi > 0:
                return False
        return True

    def chain(self, c, sg, ta, A, tb, B):
        SD = self.SD
        for j in range(5):                                   # order condition (O)
            if not (-2 * SD < sg[j] < 2 * SD):
                return False
            if not (sg[j] - sg[(j + 1) % 5] < SD):
                return False
        for i in range(5):                                   # apertures
            u = self.chord(i, sg, 2)
            w = self.chord(i, sg, 3)
            lo, hi = bounds(c, u, (0, 0), w, (0, 0), 1, 0)
            if lo <= 0:
                return False
            lo, hi = bounds(c, u, (0, 0), w, (0, 0), self.Tn, -self.Td)
            if lo < 0:
                return False
        if ta == 0:                                          # all-A set: rule A (Lemma 3.4) or rule O
            if not any(sg[j] <= 0 and sg[(j + 2) % 5] <= SD for j in range(5)):
                return False
        elif not self.point_rule(c, sg, 2, A[0], A[1]):
            return False
        if tb == 0:                                          # all-B set: rule B (Lemma 3.5) or rule O
            if not any(sg[k] >= 0 and sg[(k + 3) % 5] >= -SD for k in range(5)):
                return False
        elif not self.point_rule(c, sg, 3, B[0], B[1]):
            return False
        return True


def read_tree(path):
    data = open(path, "rb").read()
    assert data[:4] == b"FLD2", "not a tree file of cert_f1.c"
    U, SD, Tn, Td, Hn, Hd, D0 = struct.unpack_from("<7i", data, 4)
    return data, 32, (U, SD, Tn, Td, Hn, Hd)


def parse_leaf(data, pos, kind):
    """returns (payload, new position)"""
    if kind in (K_NONCONVEX, K_LONG, K_ANGLE, K_THIN):
        return data[pos], pos + 1
    if kind == K_SYM:
        return None, pos
    if kind == K_CHAIN:
        sg = struct.unpack_from("<5h", data, pos)
        pos += 10
        ta = data[pos]
        pos += 1
        A = None
        if ta:
            tri = data[pos]
            ox, oy = struct.unpack_from("<2i", data, pos + 1)
            pos += 9
            A = (tri, (ox, oy))
        tb = data[pos]
        pos += 1
        B = None
        if tb:
            tri = data[pos]
            ox, oy = struct.unpack_from("<2i", data, pos + 1)
            pos += 9
            B = (tri, (ox, oy))
        return (sg, ta, A, tb, B), pos
    raise AssertionError("unknown or open node kind %d" % kind)


def verify(path, keep=False):
    data, pos, par = read_tree(path)
    U = par[0]
    chk = Checker(*par)
    root = ([0, 0, -U, 0, -U, 0], [2 * U, U, 2 * U, 2 * U, U, U])    # the box R of Lemma 1.3
    stack = [(root[0], root[1], -1)]   # (box, index of the split node whose second child this is, or -1)
    counts = {}
    nsplit = 0
    nodes = [] if keep else None      # for --spot: [kind, payload or (dim, mid), index of second child]
    nnodes = 0
    t0 = time.time()
    while stack:
        lo, hi, parent = stack.pop()
        if keep and parent >= 0:
            nodes[parent][2] = nnodes
        kind = data[pos]
        pos += 1
        if kind == K_SPLIT:
            k = data[pos]
            pos += 1
            assert 0 <= k < 6
            mid = lo[k] + (hi[k] - lo[k]) // 2
            lo2 = list(lo)
            hi1 = list(hi)
            hi1[k] = mid
            lo2[k] = mid
            stack.append((lo2, hi, nnodes))   # second child, read after the whole first subtree
            stack.append((lo, hi1, -1))
            nsplit += 1
            if keep:
                nodes.append([K_SPLIT, (k, mid), None])
            nnodes += 1
            continue
        payload, pos = parse_leaf(data, pos, kind)
        c = chk.ctx(lo, hi)
        if kind == K_SYM:
            ok = hi[1] < lo[5]                       # y2 < y4 on the whole box
        elif kind == K_NONCONVEX:
            ok = payload < 10 and chk.nonconvex(c, payload)
        elif kind == K_LONG:
            ok = chk.long_edge(c, payload)
        elif kind == K_ANGLE:
            ok = payload < 5 and chk.small_angle(c, payload)
        elif kind == K_THIN:
            ok = payload < 10 and chk.thin(c, payload)
        else:
            sg, ta, A, tb, B = payload
            ok = chk.chain(c, sg, ta, A, tb, B)
        if not ok:
            print("FAILED leaf: kind", kind, "payload", payload, "box", lo, hi)
            return None
        counts[kind] = counts.get(kind, 0) + 1
        if keep:
            nodes.append([kind, payload, None])
        nnodes += 1
    assert pos == len(data), "trailing data after the tree"
    print("tree: %d splits, %d leaves, all leaves verified exactly (%.0f s)" % (nsplit, sum(counts.values()), time.time() - t0))
    for k in sorted(counts):
        print("  %-12s %9d" % (NAMES[k], counts[k]))
    print("parameters: tan bound %d/%d < tan(pi/5), half-angle bound %d/%d < tan(pi/10), unit 1/%d, slider unit 1/%d"
          % (par[2], par[3], par[4], par[5], par[0], par[1]))
    return nodes, par


# ---------------------------------------------------------------------------------------------------------
# Spot test (floating point): random pentagons, normalised as in Lemma 1.2, located in the tree; the wedges of
# the leaf certificate are rebuilt and tested on sample points.  This tests the lemmas of sections 2-4 and the
# reading of the certificates; it is evidence, not proof.

def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def random_pentagon(rng):
    while True:
        mode = rng.randrange(4)
        if mode == 0:
            th = sorted(rng.uniform(0, 2 * math.pi) for _ in range(5))
            r = [rng.uniform(0.2, 1) for _ in range(5)]
        elif mode == 1:
            th = [2 * math.pi * (i + 0.9 * (rng.random() - 0.5)) / 5 for i in range(5)]
            r = [0.3 + 0.7 * rng.random() for _ in range(5)]
        elif mode == 2:
            th = sorted(rng.uniform(0, 2 * math.pi) for _ in range(5))
            r = [1.0] * 5
        else:   # near-degenerate: a random quadrilateral or triangle with extra vertices pushed slightly out
            th = sorted(rng.uniform(0, 2 * math.pi) for _ in range(5))
            r = [1.0 - 10 ** rng.uniform(-4, -1) * rng.random() for _ in range(5)]
            k = rng.randrange(5)
            th[k] = th[(k + 1) % 5] - 10 ** rng.uniform(-4, -1) if rng.random() < 0.5 else th[k]
            th.sort()
        V = [(r[i] * math.cos(th[i]), r[i] * math.sin(th[i])) for i in range(5)]
        if all(cross(sub(V[j], V[i]), sub(V[k], V[i])) > 1e-9 for (i, j, k) in TRI):
            return V


def normalise(V):
    """Lemma 1.2: longest edge to (0,0)-(1,0), counterclockwise, y2 >= y4"""
    L = [math.dist(V[i], V[(i + 1) % 5]) for i in range(5)]
    i0 = max(range(5), key=lambda i: L[i])
    V = [V[(i0 + i) % 5] for i in range(5)]
    ox, oy = V[0]
    dx, dy = V[1][0] - ox, V[1][1] - oy
    n2 = dx * dx + dy * dy
    W = [(((x - ox) * dx + (y - oy) * dy) / n2, ((y - oy) * dx - (x - ox) * dy) / n2) for (x, y) in V]
    W[0], W[1] = (0.0, 0.0), (1.0, 0.0)
    if W[2][1] < W[4][1]:
        R = [(1 - x, y) for (x, y) in W]
        W = [R[1], R[0], R[4], R[3], R[2]]
        W[0], W[1] = (0.0, 0.0), (1.0, 0.0)
    return W


def locate(nodes, par, W):
    U = par[0]
    coords = [W[2][0] * U, W[2][1] * U, W[3][0] * U, W[3][1] * U, W[4][0] * U, W[4][1] * U]
    idx = 0
    while nodes[idx][0] == K_SPLIT:
        k, mid = nodes[idx][1]
        idx = idx + 1 if coords[k] <= mid else nodes[idx][2]
    return nodes[idx]


def in_wedge(V, a, b, x, eps=1e-9):
    return cross(sub(a, V), sub(x, V)) >= -eps and cross(sub(x, V), sub(b, V)) >= -eps


def angle(V, a, b):
    u, w = sub(a, V), sub(b, V)
    return math.atan2(cross(u, w), u[0] * w[0] + u[1] * w[1])


def sample_points(W, rng, n):
    pts = list(W)
    for i in range(5):                       # points on and near the boundary, and near the vertices
        a, b = W[i], W[(i + 1) % 5]
        for s in (0.001, 0.01, 0.1, 0.3, 0.5, 0.7, 0.9, 0.99, 0.999):
            pts.append((a[0] + s * (b[0] - a[0]), a[1] + s * (b[1] - a[1])))
    c = (sum(p[0] for p in W) / 5, sum(p[1] for p in W) / 5)
    base = list(pts)
    for p in base:
        for s in (0.001, 0.02, 0.2):
            pts.append((p[0] + s * (c[0] - p[0]), p[1] + s * (c[1] - p[1])))
    for _ in range(n):
        w = [rng.random() ** rng.choice((1, 3)) for _ in range(5)]
        t = sum(w)
        pts.append((sum(w[i] * W[i][0] for i in range(5)) / t, sum(w[i] * W[i][1] for i in range(5)) / t))
    return pts


def spot(nodes, par, N, seed=1):
    rng = random.Random(seed)
    SD = par[1]
    stats = {}
    worst = 0.0
    for trial in range(N):
        W = normalise(random_pentagon(rng))
        kind, payload, _ = locate(nodes, par, W)
        stats[kind] = stats.get(kind, 0) + 1
        pts = sample_points(W, rng, 400)
        if kind == K_ANGLE:
            i = payload
            wedges = [(W[i], W[(i + 1) % 5], W[(i + 4) % 5])]
        elif kind == K_THIN:
            a, b = PAIR[payload]
            t = math.tan(math.pi / 10)
            wedges = []
            for (p, q) in ((a, b), (b, a)):
                d = sub(W[q], W[p])
                n = (-d[1], d[0])
                wedges.append((W[p], (W[p][0] + d[0] - t * n[0], W[p][1] + d[1] - t * n[1]),
                               (W[p][0] + d[0] + t * n[0], W[p][1] + d[1] + t * n[1])))
        elif kind == K_CHAIN:
            sg = payload[0]
            P = []
            for j in range(5):
                parj = j * SD + sg[j]
                m = parj // SD
                s = (parj - m * SD) / SD
                a, b = W[m % 5], W[(m + 1) % 5]
                P.append((a[0] + s * (b[0] - a[0]), a[1] + s * (b[1] - a[1])))
            wedges = [(W[i], P[(i + 2) % 5], P[(i + 3) % 5]) for i in range(5)]
        else:
            print("SPOT FAILURE: pentagon of the normalised domain fell into a leaf labelled", NAMES.get(kind, kind), W)
            return False
        for (V, a, b) in wedges:
            al = angle(V, a, b)
            worst = max(worst, al)
            if not (0 < al <= math.pi / 5 + 1e-12):
                print("SPOT FAILURE: aperture", math.degrees(al), "kind", NAMES[kind], W)
                return False
        for x in pts:
            if not any(in_wedge(V, a, b, x) for (V, a, b) in wedges):
                print("SPOT FAILURE: uncovered point", x, "kind", NAMES[kind], "payload", payload, W)
                return False
    print("spot test: %d random pentagons, every sample point covered; largest wedge angle %.4f deg; leaf kinds:"
          % (N, math.degrees(worst)), {NAMES[k]: v for k, v in stats.items()})
    return True


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print(__doc__)
        sys.exit(1)
    want_spot = "--spot" in sys.argv
    res = verify(sys.argv[1], keep=want_spot)
    if res is None:
        print("RESULT: FAILED")
        sys.exit(2)
    if want_spot:
        n = int(sys.argv[sys.argv.index("--spot") + 1])
        if not spot(res[0], res[1], n):
            print("RESULT: tree verified, SPOT TEST FAILED")
            sys.exit(3)
    print("RESULT: every leaf of the subdivision of the root box is verified")
