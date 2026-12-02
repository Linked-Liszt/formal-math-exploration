#!/usr/bin/env python3
"""Checks for results/daxm-dilatation-from-equilibrium (lead EXP-02).

Two layers.

  python3 verify.py            EXACT checks, standard library only (fractions), about 1 second.
  python3 verify.py --numerics noise tables, analytic convergence and synthetic finite-element tests (numpy, scipy,
                               sympy, pyamg), about 2 min,
                               peak memory below 3 GB.  Run as
      lean/capped.sh -m 8G uv run --with numpy --with scipy --with sympy --with pyamg \
          python results/daxm-dilatation-from-equilibrium/verify.py --numerics

Exact part (every number is a Fraction; nothing is rounded):
  E1  cubic stiffness in rational orientations: C:I = 3K I and C maps traceless to traceless (exact).
  E2  hexagonal: C:I = diag(alpha, alpha, gamma); interface pinning <=> n is not an eigenvector of A2^{-1} A1;
      the Zn worked example with Ledbetter (1977) room-temperature averages.
  E3  exact end-to-end test of the face-difference (finite-volume) scheme: an exactly equilibrated discrete stress
      field with a traction-free top in a cubic polycrystal; the dilatation is recovered exactly from deviatoric
      strain + orientations; a buried block is determined up to one constant, fixed by one energy-scan voxel.
  E4  null modes: face scheme (graph) vs collocated central differences (checkerboards), exact ranks.
  E5  periodic symbol: |W:S|^2 <= (2/3)|u|^4 |S|_F^2 for traceless S at many exact rational points; the
      least-squares estimator is a contraction on the periodic grid (exact DFT-free check on a 4x4x4 torus).
  E6  1-D Green function of the anchored column = min(i,j); exact variance of direct path integration.
"""
import sys, time, itertools, random
from fractions import Fraction as Fr

T0 = time.time()
FAILS = []


def check(cond, msg):
    print(("  ok   " if cond else "  FAIL ") + msg)
    if not cond:
        FAILS.append(msg)


# ----------------------------------------------------------------------------------------------------------
# small exact tensor algebra on 3x3 matrices (lists of lists of Fractions)
# ----------------------------------------------------------------------------------------------------------
def zeros():
    return [[Fr(0)] * 3 for _ in range(3)]


def eye():
    return [[Fr(int(i == j)) for j in range(3)] for i in range(3)]


def mat(a):
    return [[Fr(x) for x in row] for row in a]


def mm(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def tr(a):
    return a[0][0] + a[1][1] + a[2][2]


def T(a):
    return [[a[j][i] for j in range(3)] for i in range(3)]


def add(a, b, cb=1):
    return [[a[i][j] + cb * b[i][j] for j in range(3)] for i in range(3)]


def scal(c, a):
    return [[c * a[i][j] for j in range(3)] for i in range(3)]


def dev(a):
    t = tr(a) / 3
    return [[a[i][j] - (t if i == j else 0) for j in range(3)] for i in range(3)]


def frob2(a):
    return sum(a[i][j] * a[i][j] for i in range(3) for j in range(3))


def quat_rot(q):
    """Rational rotation matrix from an integer quaternion (a,b,c,d)."""
    a, b, c, d = q
    n = Fr(a * a + b * b + c * c + d * d)
    M = [[a*a+b*b-c*c-d*d, 2*(b*c-a*d), 2*(b*d+a*c)],
         [2*(b*c+a*d), a*a-b*b+c*c-d*d, 2*(c*d-a*b)],
         [2*(b*d-a*c), 2*(c*d+a*b), a*a-b*b-c*c+d*d]]
    return [[Fr(M[i][j]) / n for j in range(3)] for i in range(3)]


def cubic_apply(c11, c12, c44, e):
    """sigma = C:e in the crystal frame (cubic)."""
    t = tr(e)
    s = zeros()
    for i in range(3):
        s[i][i] = (c11 - c12) * e[i][i] + c12 * t
        for j in range(3):
            if i != j:
                s[i][j] = 2 * c44 * e[i][j]
    return s


def cubic_dev_inverse(c11, c12, c44, s):
    """e = C^{-1}:s for TRACELESS s in the crystal frame (cubic)."""
    e = zeros()
    for i in range(3):
        e[i][i] = s[i][i] / (c11 - c12)
        for j in range(3):
            if i != j:
                e[i][j] = s[i][j] / (2 * c44)
    return e


def hex_apply(c11, c12, c13, c33, c44, e):
    """sigma = C:e in the crystal frame, c-axis along x3 (hexagonal, C66 = (C11-C12)/2)."""
    s = zeros()
    s[0][0] = c11 * e[0][0] + c12 * e[1][1] + c13 * e[2][2]
    s[1][1] = c12 * e[0][0] + c11 * e[1][1] + c13 * e[2][2]
    s[2][2] = c13 * (e[0][0] + e[1][1]) + c33 * e[2][2]
    s[1][2] = s[2][1] = 2 * c44 * e[1][2]
    s[0][2] = s[2][0] = 2 * c44 * e[0][2]
    s[0][1] = s[1][0] = (c11 - c12) * e[0][1]
    return s


def rotated(apply0, R):
    """C' = R * C : the stiffness rotated into the sample frame, as a function on matrices."""
    return lambda e: mm(mm(R, apply0(mm(mm(T(R), e), R))), T(R))


def basis_sym():
    out = []
    for i in range(3):
        for j in range(i, 3):
            m = zeros()
            m[i][j] = m[j][i] = Fr(1)
            out.append(m)
    return out


QUATS = [(1, 2, 3, 4), (2, 1, 1, 1), (3, 1, 2, 0), (1, 1, 1, 0), (5, 1, -2, 3), (4, -3, 1, 2), (1, 0, 0, 0),
         (2, 3, -1, 5), (7, 1, 1, -3), (1, -4, 2, 2)]

# Elastic constants.  Zn: room-temperature AVERAGE values of Ledbetter, J. Phys. Chem. Ref. Data 6, 1181 (1977),
# Table 2 (units 10^11 N/m^2 there; here GPa): C11 163.0, C33 60.3, C44 39.4, C12 30.6, C13 48.1.
ZN = (Fr(1630, 10), Fr(306, 10), Fr(481, 10), Fr(603, 10), Fr(394, 10))   # C11, C12, C13, C33, C44
# Cubic constants used only for exact algebra and synthetic tests (results do not depend on their exact values):
# Cu-like strongly anisotropic set (Zener ratio about 3.2), GPa.
CU = (Fr(1684, 10), Fr(1214, 10), Fr(754, 10))


def E1():
    print("E1  cubic identities in rational orientations (exact)")
    c11, c12, c44 = CU
    K3 = c11 + 2 * c12
    ok_iso = ok_tr = ok_inv = True
    for q in QUATS:
        R = quat_rot(q)
        check(mm(R, T(R)) == eye(), f"quaternion {q}: R R^T = I exactly") if q == QUATS[0] else None
        C = rotated(lambda e: cubic_apply(c11, c12, c44, e), R)
        a = C(eye())
        ok_iso &= (a == scal(K3, eye()))
        for b in basis_sym():
            if tr(b) == 0 or True:
                e0 = dev(b)
                ok_tr &= (tr(C(e0)) == 0)
                # compliance on deviatoric space, rotated, inverts C exactly
                Sinv = rotated(lambda s: cubic_dev_inverse(c11, c12, c44, s), R)
                ok_inv &= (Sinv(C(e0)) == e0)
    check(ok_iso, f"C:I = (C11+2C12) I = 3K I for all {len(QUATS)} rotations")
    check(ok_tr, "tr(C:e') = 0 for every traceless e' (basis) and every rotation")
    check(ok_inv, "deviatoric compliance inverts C on traceless tensors exactly")


def E2():
    print("E2  hexagonal C:I and interface pinning (exact)")
    c11, c12, c13, c33, c44 = ZN
    alpha, gamma = c11 + c12 + c13, 2 * c13 + c33
    a0 = hex_apply(*ZN, eye())
    check(a0 == mat([[alpha, 0, 0], [0, alpha, 0], [0, 0, gamma]]), f"Zn: C:I = diag(alpha,alpha,gamma), alpha="
          f"{float(alpha):.1f} GPa, gamma={float(gamma):.1f} GPa, ratio {float(alpha/gamma):.4f}")
    # pinning criterion: (c1 A1 - c2 A2) n = 0 has only the zero solution iff A1 n, A2 n independent.
    # A1 n || A2 n  <=>  A2^{-1} A1 n = lam n  (n eigenvector).  Check exactly on rational examples.

    def cross(u, v):
        return [u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0]]

    def mv(m, v):
        return [sum(m[i][k] * v[k] for k in range(3)) for i in range(3)]

    def inv3(m):
        d = (m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1]) - m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])
             + m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]))
        adj = [[m[(j+1) % 3][(i+1) % 3]*m[(j+2) % 3][(i+2) % 3] - m[(j+1) % 3][(i+2) % 3]*m[(j+2) % 3][(i+1) % 3]
                for j in range(3)] for i in range(3)]
        return [[adj[i][j] / d for j in range(3)] for i in range(3)]
    ok = True
    count_par = 0
    rnd = random.Random(1)
    for q1, q2 in itertools.combinations(QUATS[:6], 2):
        R1, R2 = quat_rot(q1), quat_rot(q2)
        A1 = mm(mm(R1, a0), T(R1))
        A2 = mm(mm(R2, a0), T(R2))
        M = mm(inv3(A2), A1)
        # test normals: random small integer vectors, plus c1 x c2 (common perpendicular of the c-axes)
        c1 = [R1[i][2] for i in range(3)]
        c2 = [R2[i][2] for i in range(3)]
        normals = [[Fr(rnd.randint(-3, 3)) for _ in range(3)] for _ in range(12)] + [cross(c1, c2)]
        for n in normals:
            if all(x == 0 for x in n):
                continue
            par = all(x == 0 for x in cross(mv(A1, n), mv(A2, n)))
            eig = all(x == 0 for x in cross(mv(M, n), n))
            ok &= (par == eig)
            count_par += par
        # the common perpendicular of the two c-axes is always degenerate, with ratio 1
        n = cross(c1, c2)
        ok &= all(x == 0 for x in cross(mv(A1, n), mv(A2, n))) and mv(A1, n) == mv(A2, n)
        # the other two eigen-directions lie in span(c1, c2): M maps that plane into itself
        for c in (c1, c2):
            Mc = mv(M, c)
            ok &= sum(Mc[i] * n[i] for i in range(3)) == 0
    check(ok, "A1 n || A2 n  <=>  n is an eigenvector of A2^{-1} A1 (exact, 15 grain pairs x 13 normals); "
              f"n = c1 x c2 always degenerate with ratio 1; A2^-1 A1 maps span(c1,c2) to itself "
              f"({count_par} degenerate cases met)")
    # Worked example: grain 1 c-axis along x3 (surface normal), grain 2 c-axis tilted by angle with
    # cos = 4/5, sin = 3/5 about x1; vertical boundary with normal x2.
    A1 = a0
    R2 = mat([[1, 0, 0], [0, Fr(4, 5), Fr(-3, 5)], [0, Fr(3, 5), Fr(4, 5)]])   # rotation about x1
    A2 = mm(mm(R2, a0), T(R2))
    n = [Fr(0), Fr(1), Fr(0)]
    v1, v2 = mv(A1, n), mv(A2, n)
    cr = cross(v1, v2)
    s2 = sum(x*x for x in cr) / (sum(x*x for x in v1) * sum(x*x for x in v2))
    print(f"     Zn bicrystal (c1 || x3, c2 tilted acos(4/5)=36.87 deg about x1, boundary normal x2):")
    print(f"     A1 n = {[float(x) for x in v1]},  A2 n = {[round(float(x), 3) for x in v2]} (GPa, C:I applied to n)")
    print(f"     sin^2 angle = {s2} = {float(s2):.5f}, sin = {float(s2)**0.5:.4f}")
    check(cr[0] == 0 and cr[1] == 0 and cr[2] == 0 and False or s2 > 0, "worked example pins (angle nonzero)")
    # the pinning comes only from the shear component sigma_23: theta A2_23 is the only theta-dependent
    # traction component that differs between the grains
    check(A2[2][1] != 0 and A1[2][1] == 0 and A2[1][1] != A1[1][1],
          f"pinning acts through sigma_23 (A2_23 = {float(A2[2][1]):.3f} GPa) and sigma_22")
    # same geometry with the Ti-like constants of the lead (typed from memory there; NOT checked against a source)
    ti = (Fr(1624, 10), Fr(920, 10), Fr(690, 10), Fr(1807, 10), Fr(467, 10))
    b0 = hex_apply(*ti, eye())
    u1, u2 = mv(b0, n), mv(mm(mm(R2, b0), T(R2)), n)
    cr = cross(u1, u2)
    s2ti = sum(x*x for x in cr) / (sum(x*x for x in u1) * sum(x*x for x in u2))
    print(f"     same geometry, Ti-like constants of the lead (unverified): alpha/gamma = "
          f"{float(b0[0][0] / b0[2][2]):.4f}, sin = {float(s2ti) ** 0.5:.4f}; Zn/Ti ratio of sines = "
          f"{(float(s2) / float(s2ti)) ** 0.5:.1f}")


# ----------------------------------------------------------------------------------------------------------
# the discrete scheme (face differences, finite volume / MAC type), exact version
# ----------------------------------------------------------------------------------------------------------
def build_equations(shape, mask, s, h, free_top, anchors=None):
    """Equations of the face-difference scheme.

    shape (n1,n2,n3), axis 3 = depth, index 0 = top layer; mask: set of mapped voxels; s[v] = 3x3 deviatoric stress
    (cubic: C:e'), h = (h1,h2,h3).  Returns list of (coeffs dict {voxel: c}, rhs, weight) for equations
    sum c p = rhs, in gradient units, weight = 1.  Face (v, v+e_k): (p_w - p_v)/h_k = r_{v,k}.
    Free top: shear s_3j vanishes on x3 = 0 (ghost value -s_3j(top)), and the half-cell anchor
    p_v = -s_33(v) - (h3/8) sum_j (s_3j(v+e_j) - s_3j(v-e_j))/h_j, written as (p_v - b_v)/(h3/2) = 0.
    anchors: optional dict {voxel: value of p} (energy-scan voxels), weight 1 in the same units as faces.
    """
    E = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]

    def plus(v, k, sgn=1):
        return (v[0] + sgn * E[k][0], v[1] + sgn * E[k][1], v[2] + sgn * E[k][2])

    def sval(v, a, b):
        """s_ab at voxel v, with the free-surface ghost layer above the top."""
        if v in mask:
            return s[v][a][b]
        if free_top and v[2] == -1 and (v[0], v[1], 0) in mask and {a, b} in ({0, 2}, {1, 2}):
            return -s[(v[0], v[1], 0)][a][b]
        return None

    eqs = []
    for v in sorted(mask):
        for k in range(3):
            w = plus(v, k)
            if w not in mask:
                continue
            rhs = -(s[w][k][k] - s[v][k][k]) / h[k]
            ok = True
            for j in range(3):
                if j == k:
                    continue
                vals = [sval(plus(v, j), k, j), sval(plus(w, j), k, j), sval(plus(v, j, -1), k, j),
                        sval(plus(w, j, -1), k, j)]
                if any(x is None for x in vals):
                    ok = False
                    break
                rhs -= (vals[0] + vals[1] - vals[2] - vals[3]) / (4 * h[j])
            if ok:
                eqs.append(({w: 1 / h[k], v: -1 / h[k]}, rhs))
        if free_top and v[2] == 0:
            nb = [plus(v, 0), plus(v, 0, -1), plus(v, 1), plus(v, 1, -1)]
            if all(x in mask for x in nb):
                b = -s[v][2][2] - h[2] / 8 * ((s[nb[0]][2][0] - s[nb[1]][2][0]) / h[0]
                                             + (s[nb[2]][2][1] - s[nb[3]][2][1]) / h[1])
                eqs.append(({v: 2 / h[2]}, 2 * b / h[2]))
    if anchors:
        for v, val in anchors.items():
            eqs.append(({v: Fr(1)}, val))
    return eqs


def components(eqs):
    """Connected components of the voxel graph; each component flagged anchored or not."""
    adj, anchored, verts = {}, set(), set()
    for co, _ in eqs:
        ks = list(co)
        verts.update(ks)
        if len(ks) == 1:
            anchored.add(ks[0])
        else:
            a, b = ks
            adj.setdefault(a, set()).add(b)
            adj.setdefault(b, set()).add(a)
    seen, comps = set(), []
    for v in sorted(verts):
        if v in seen:
            continue
        stack, comp = [v], []
        seen.add(v)
        while stack:
            x = stack.pop()
            comp.append(x)
            for y in adj.get(x, ()):
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        comps.append((comp, any(x in anchored for x in comp)))
    return comps


def solve_exact(eqs, gauge):
    """Exact least squares: normal equations with an added gauge p = 0 at one vertex of each unanchored
    component (gauge: list of vertices).  Gaussian elimination in Fractions."""
    verts = sorted({v for co, _ in eqs for v in co})
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    N = [dict() for _ in range(n)]
    rhs = [Fr(0)] * n
    for co, r in eqs:
        items = [(idx[v], c) for v, c in co.items()]
        for i, ci in items:
            rhs[i] += ci * r
            for j, cj in items:
                N[i][j] = N[i].get(j, Fr(0)) + ci * cj
    for g in gauge:
        i = idx[g]
        N[i][i] = N[i].get(i, Fr(0)) + 1
    # dense elimination (n is small here)
    A = [[N[i].get(j, Fr(0)) for j in range(n)] + [rhs[i]] for i in range(n)]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        pv = A[c][c]
        row = [x / pv for x in A[c]]
        A[c] = row
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], row)]
    return {v: A[idx[v]][n] for v in verts}


def exact_equilibrium_field(shape, mask, h, rnd, free_top=True):
    """An exactly equilibrated discrete stress field for the face scheme.

    Off-diagonal stresses are arbitrary; sigma_kk is integrated along k-lines so that every face equation of
    `build_equations` holds with p = tr(sigma)/3 and s = dev(sigma); sigma_33 in the top layer satisfies the
    half-cell traction-free anchor.  Returns sigma[v]."""
    n1, n2, n3 = shape
    sig = {v: zeros() for v in mask}
    for v in mask:
        for (a, b) in ((0, 1), (0, 2), (1, 2)):
            x = Fr(rnd.randint(-9, 9), rnd.randint(1, 3))
            sig[v][a][b] = sig[v][b][a] = x
    E = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]

    def plus(v, k, sgn=1):
        return (v[0] + sgn * E[k][0], v[1] + sgn * E[k][1], v[2] + sgn * E[k][2])

    def sval(v, a, b):
        if v in mask:
            return sig[v][a][b]
        if free_top and v[2] == -1 and (v[0], v[1], 0) in mask and {a, b} in ({0, 2}, {1, 2}):
            return -sig[(v[0], v[1], 0)][a][b]
        return None

    def transverse(v, k):
        w = plus(v, k)
        tot = Fr(0)
        for j in range(3):
            if j == k:
                continue
            vals = [sval(plus(v, j), k, j), sval(plus(w, j), k, j), sval(plus(v, j, -1), k, j),
                    sval(plus(w, j, -1), k, j)]
            if any(x is None for x in vals):
                return None
            tot += (vals[0] + vals[1] - vals[2] - vals[3]) / (4 * h[j])
        return tot
    # sigma_kk along lines: start value random (k = 1, 2) or from the anchor (k = 3, free top)
    for k in range(3):
        starts = [v for v in sorted(mask) if plus(v, k, -1) not in mask]
        for v0 in starts:
            if k == 2 and free_top and v0[2] == 0:
                nb = [plus(v0, 0), plus(v0, 0, -1), plus(v0, 1), plus(v0, 1, -1)]
                if all(x in mask for x in nb):
                    val = -h[2] / 8 * ((sig[nb[0]][2][0] - sig[nb[1]][2][0]) / h[0]
                                       + (sig[nb[2]][2][1] - sig[nb[3]][2][1]) / h[1])
                else:
                    val = Fr(rnd.randint(-9, 9))
            else:
                val = Fr(rnd.randint(-9, 9))
            v = v0
            sig[v][k][k] = val
            while plus(v, k) in mask:
                t = transverse(v, k)
                w = plus(v, k)
                if t is None:          # no equation on this face: free choice
                    sig[w][k][k] = Fr(rnd.randint(-9, 9))
                else:
                    sig[w][k][k] = sig[v][k][k] - h[k] * t
                v = w
    return sig


def E3():
    print("E3  exact end-to-end test of the face scheme in a cubic polycrystal")
    rnd = random.Random(7)
    shape = (5, 5, 4)
    h = (Fr(1), Fr(1), Fr(2))           # anisotropic voxels: depth step twice the lateral step
    mask = {(i, j, k) for i in range(5) for j in range(5) for k in range(4)}
    sig = exact_equilibrium_field(shape, mask, h, rnd)
    c11, c12, c44 = CU
    K = (c11 + 2 * c12) / 3
    # grains: three cubic grains with rational orientations, boundaries inside the block
    grain = {v: (0 if v[0] < 2 else (1 if v[2] < 2 else 2)) for v in mask}
    Rg = [quat_rot(QUATS[0]), quat_rot(QUATS[4]), quat_rot(QUATS[7])]
    Cg = [rotated(lambda e, R=R: cubic_apply(c11, c12, c44, e), R) for R in Rg]
    Sg = [rotated(lambda s, R=R: cubic_dev_inverse(c11, c12, c44, s), R) for R in Rg]
    # what Laue measures: deviatoric elastic strain e' = dev(S:sigma); for cubic e' = S_dev : dev(sigma)
    eprime = {v: Sg[grain[v]](dev(sig[v])) for v in mask}
    check(all(tr(eprime[v]) == 0 for v in mask), "measured strain is traceless (deviatoric)")
    # the algorithm: s = C:e' (orientation known), then face least squares anchored on the free top
    s = {v: Cg[grain[v]](eprime[v]) for v in mask}
    check(all(s[v] == dev(sig[v]) for v in mask), "C:e' reproduces the deviatoric stress exactly (cubic)")
    eqs = build_equations(shape, mask, s, h, free_top=True)
    comps = components(eqs)
    print(f"     {len(eqs)} equations, {sum(len(c) for c, _ in comps)} unknown voxels, "
          f"{len(comps)} component(s), anchored: {[a for _, a in comps]}")
    p = solve_exact(eqs, [])
    exact = all(p[v] == tr(sig[v]) / 3 for v in p)
    check(exact, "recovered pressure equals tr(sigma)/3 exactly on every determined voxel; theta = p/K exact")
    resid = sum((sum(c * p[v] for v, c in co.items()) - r) ** 2 for co, r in eqs)
    check(resid == 0, "consistency residual is exactly zero for equilibrated data")
    lost = sorted(mask - set(p))
    print(f"     voxels not determined (stencil support only): {len(lost)} of {len(mask)} "
          f"(the corner columns and bottom-ring voxels)")
    # --- missing layer: buried block not connected to the free surface
    shape2 = (5, 5, 7)
    full2 = {(i, j, k) for i in range(5) for j in range(5) for k in range(7)}
    grain = {v: (0 if v[0] < 2 else (1 if v[2] < 4 else 2)) for v in full2}
    mask2 = {v for v in full2 if v[2] != 2}
    sig2 = exact_equilibrium_field(shape2, mask2, h, random.Random(11))
    s2 = {v: Cg[grain[v]](Sg[grain[v]](dev(sig2[v]))) for v in mask2}
    eqs2 = build_equations(shape2, mask2, s2, h, free_top=True)
    comps2 = components(eqs2)
    unanch = [c for c, a in comps2 if not a]
    check(len(comps2) == 2 and len(unanch) == 1, f"7-layer block with layer x3-index 2 unmapped: 2 components, "
          f"{len(unanch)} without anchor (the buried block)")
    p2 = solve_exact(eqs2, [unanch[0][0]])
    diffs = {p2[v] - tr(sig2[v]) / 3 for v in unanch[0]}
    top_ok = all(p2[v] == tr(sig2[v]) / 3 for c, a in comps2 if a for v in c)
    check(top_ok and len(diffs) == 1, "top block exact; buried block off by ONE constant "
          f"({float(next(iter(diffs))):.3f}), i.e. theta determined up to one constant per component")
    # one energy-scan voxel in the buried block: theta measured there => p known there
    vE = unanch[0][len(unanch[0]) // 2]
    eqs3 = build_equations(shape2, mask2, s2, h, free_top=True, anchors={vE: tr(sig2[vE]) / 3})
    p3 = solve_exact(eqs3, [])
    check(all(p3[v] == tr(sig2[v]) / 3 for v in p3), f"one energy-scan voxel {vE} fixes the buried block exactly")
    # one reflection energy suffices: with e' known, eps_nn = n.e'.n + theta/3 gives theta from one d-spacing
    n = [Fr(1), Fr(2), Fr(2)]
    nn = sum(x * x for x in n)
    S0 = Sg[grain[vE]]
    eps_full = add(S0(dev(sig2[vE])), scal(tr(sig2[vE]) / 3 / K / 3, eye()))   # full elastic strain
    eps_nn = sum(n[i] * eps_full[i][j] * n[j] for i in range(3) for j in range(3)) / nn
    e_nn = sum(n[i] * eprime_v * n[j] for i in range(3) for j in range(3)
               for eprime_v in [S0(dev(sig2[vE]))[i][j]]) / nn
    theta_from_one_spot = 3 * (eps_nn - e_nn)
    check(theta_from_one_spot == tr(sig2[vE]) / 3 / K, "one spot energy (one d-spacing) at one voxel gives theta "
          "there exactly, given e'")
    # --- no free surface at all (top not mapped as free): one constant for the whole block
    eqs4 = build_equations(shape, mask, s, h, free_top=False)
    comps4 = components(eqs4)
    check(len(comps4) == 1 and not comps4[0][1], "without the free-surface condition the block has exactly one "
          "undetermined constant")


# ----------------------------------------------------------------------------------------------------------
def rank_exact(rows, ncols):
    """Rank over Q of a list of sparse rows {col: Fraction}."""
    piv_rows = {}          # pivot col -> row (dict), rows kept reduced
    rank = 0
    for r in rows:
        r = {c: Fr(v) for c, v in r.items() if v != 0}
        while r:
            c = min(r)
            if c in piv_rows:
                pr = piv_rows[c]
                f = r[c] / pr[c]
                for cc, vv in pr.items():
                    nv = r.get(cc, Fr(0)) - f * vv
                    if nv == 0:
                        r.pop(cc, None)
                    else:
                        r[cc] = nv
            else:
                piv_rows[c] = r
                rank += 1
                break
    return rank


def E4():
    print("E4  null modes: face scheme versus collocated central differences (exact ranks)")
    for shape in [(6, 6, 6), (7, 6, 5)]:
        n1, n2, n3 = shape
        mask = {(i, j, k) for i in range(n1) for j in range(n2) for k in range(n3)}
        idx = {v: i for i, v in enumerate(sorted(mask))}
        zero_s = {v: zeros() for v in mask}
        eqs = build_equations(shape, mask, zero_s, (1, 1, 1), free_top=True)
        verts = {v for co, _ in eqs for v in co}
        rows = [{idx[v]: c for v, c in co.items()} for co, _ in eqs]
        null_face = len(verts) - rank_exact(rows, len(mask))
        # collocated: (p(v+e_k) - p(v-e_k))/2 at voxel centres with all six neighbours, plus the same anchors
        rows_c, verts_c = [], set()
        E = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
        for v in mask:
            nbs = [((v[0]+E[k][0], v[1]+E[k][1], v[2]+E[k][2]), (v[0]-E[k][0], v[1]-E[k][1], v[2]-E[k][2]))
                   for k in range(3)]
            if all(a in mask and b in mask for a, b in nbs):
                for a, b in nbs:
                    rows_c.append({idx[a]: Fr(1, 2), idx[b]: Fr(-1, 2)})
                    verts_c.update((a, b))
        for co, _ in eqs:
            if len(co) == 1:
                rows_c.append({idx[v]: c for v, c in co.items()})
                verts_c.update(co)
        null_col = len(verts_c) - rank_exact(rows_c, len(mask))
        # explicit null vectors: indicators of the four parity classes with odd depth index
        ok_nv = True
        for a in (0, 1):
            for b in (0, 1):
                x = {v: (1 if (v[0] % 2, v[1] % 2, v[2] % 2) == (a, b, 1) else 0) for v in verts_c}
                ok_nv &= all(sum(c * x[sorted(mask)[i]] for i, c in r.items()) == 0 for r in rows_c)
        check(ok_nv, f"{shape}: the 4 odd-depth parity-class indicators are null vectors of the collocated scheme")
        check(null_face == 0, f"{shape}: face scheme anchored on the free top: kernel dimension {null_face}")
        print(f"     {shape}: collocated central-difference scheme with the same anchors: kernel dimension "
              f"{null_col} (on {len(verts_c)} voxels)")
        check(null_col > 0, f"{shape}: collocated scheme has non-constant null modes (checkerboards)")


# ----------------------------------------------------------------------------------------------------------
def E5():
    print("E5  periodic-grid symbol bound and contraction (exact)")
    rnd = random.Random(3)

    def pyth(m, n):    # rational point on the unit circle: (sin, cos) = (2mn, m^2-n^2)/(m^2+n^2)
        d = Fr(m * m + n * n)
        return Fr(2 * m * n) / d, Fr(m * m - n * n) / d
    worst = Fr(0)
    for _ in range(400):
        sc = [pyth(rnd.randint(-9, 9) or 1, rnd.randint(1, 9)) for _ in range(3)]
        hh = [Fr(rnd.randint(1, 4)) for _ in range(3)]
        u = [2 * sc[k][0] / hh[k] for k in range(3)]               # 2 sin(xi/2)/h
        w = [2 * sc[k][0] * sc[k][1] / hh[k] for k in range(3)]     # sin(xi)/h = 2 sin cos / h
        W = [[w[a] * w[b] + (u[a] ** 2 - w[a] ** 2 if a == b else 0) for b in range(3)] for a in range(3)]
        u2 = sum(x * x for x in u)
        if u2 == 0:
            continue
        for _ in range(5):
            Sre = dev([[Fr(rnd.randint(-9, 9)) for _ in range(3)] for _ in range(3)])
            Sim = dev([[Fr(rnd.randint(-9, 9)) for _ in range(3)] for _ in range(3)])
            num = sum(W[a][b] * Sre[a][b] for a in range(3) for b in range(3)) ** 2 + \
                sum(W[a][b] * Sim[a][b] for a in range(3) for b in range(3)) ** 2
            bound = Fr(2, 3) * u2 * u2 * (frob2(Sre) + frob2(Sim))
            worst = max(worst, num / bound)
    check(worst <= 1, f"|W:S|^2 <= (2/3)|u|^4 |S|^2 at 2000 exact rational points (worst ratio {float(worst):.4f})")
    # exact contraction on a 4x4x4 torus: solve the periodic face least squares exactly for random deviatoric
    # data and compare ||p - mean||^2 with (2/3)||s - mean||^2
    n = 4
    vox = [(i, j, k) for i in range(n) for j in range(n) for k in range(n)]
    idx = {v: a for a, v in enumerate(vox)}
    worst2 = Fr(0)
    for trial in range(3):
        s = {v: dev([[Fr(rnd.randint(-5, 5)) for _ in range(3)] for _ in range(3)]) for v in vox}
        for v in vox:     # symmetrise
            m = s[v]
            s[v] = dev([[(m[a][b] + m[b][a]) / 2 for b in range(3)] for a in range(3)])
        E = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]

        def P(v, k, sg=1):
            return tuple((v[t] + sg * E[k][t]) % n for t in range(3))
        eqs = []
        for v in vox:
            for k in range(3):
                w = P(v, k)
                r = -(s[w][k][k] - s[v][k][k])
                for j in range(3):
                    if j != k:
                        r -= (s[P(v, j)][k][j] + s[P(w, j)][k][j] - s[P(v, j, -1)][k][j] - s[P(w, j, -1)][k][j]) / 4
                eqs.append(({w: Fr(1), v: Fr(-1)}, r))
        p = solve_exact(eqs, [vox[0]])
        mp = sum(p.values()) / len(vox)
        ms = [[sum(s[v][a][b] for v in vox) / len(vox) for b in range(3)] for a in range(3)]
        lhs = sum((p[v] - mp) ** 2 for v in vox)
        rhs = Fr(2, 3) * sum(frob2(add(s[v], ms, -1)) for v in vox)
        worst2 = max(worst2, lhs / rhs)
    check(worst2 <= 1, f"4x4x4 torus, exact least squares: ||p - mean||^2 / ((2/3)||s - mean||^2) <= 1 "
                       f"(worst of 3: {float(worst2):.4f})")


def E6():
    print("E6  1-D Green function and exact variance of direct path integration")
    n = 7
    L = [[Fr(0)] * n for _ in range(n)]
    for i in range(n):        # path 0-1-...-(n-1), ground edge at vertex 0 (the free surface)
        L[i][i] = Fr(2 if i < n - 1 else 1)
        if i + 1 < n:
            L[i][i + 1] = L[i + 1][i] = Fr(-1)
    M = [[Fr(min(i, j) + 1) for j in range(n)] for i in range(n)]
    prod = [[sum(L[i][k] * M[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    check(all(prod[i][j] == (1 if i == j else 0) for i in range(n) for j in range(n)),
          "grounded column Laplacian inverse is min(i,j)+1: i.i.d. face noise gives variance growing linearly "
          "with depth")
    # direct integration down one column of the face scheme: coefficient of each shear sample, exactly
    for depth in range(1, 6):
        coeff = {}
        # p_n = b_0 + sum_{m<n} h3 r_{m,3};  h = (1,1,1).  Track coefficients of s_3j(m, +-j) for j=1,2.
        for (m, side) in itertools.product(range(depth + 1), (+1, -1)):
            coeff[(m, side)] = Fr(0)
        for (m, side) in [(0, +1), (0, -1)]:
            coeff[(0, side)] += Fr(side, 8)        # anchor: -(1/8)(s(+)-s(-)) -> coefficient magnitude 1/8
        for m in range(depth):
            for side in (+1, -1):
                coeff[(m, side)] += Fr(side, 4)
                coeff[(m + 1, side)] += Fr(side, 4)
        ssq = sum(c * c for c in coeff.values())     # per transverse direction j
        check(ssq == Fr(1, 2) * depth - Fr(3, 32), f"depth index {depth}: sum of squared shear coefficients per "
              f"direction = {ssq} = n/2 - 3/32")
    print("     => Var(p_n) = Var(s_33(n)) + tau^2 (h3/h)^2 (n - 3/16) for i.i.d. shear noise tau (two directions)")



# ==========================================================================================================
# NUMERICS (only with --numerics; needs numpy, scipy, optionally pyamg and sympy)
# ==========================================================================================================
try:
    import os
    os.environ.setdefault("OMP_NUM_THREADS", "8")
    os.environ.setdefault("OPENBLAS_NUM_THREADS", "8")
    import numpy as np
    import scipy.sparse as sp
    import scipy.sparse.linalg as spla
    from scipy.sparse.csgraph import connected_components
    HAVE_NP = True
except ImportError:          # exact part runs without numpy
    HAVE_NP = False

if HAVE_NP:
    COMP = [(0, 0), (1, 1), (2, 2), (1, 2), (0, 2), (0, 1)]
    CIDX = {}
    for c, (a, b) in enumerate(COMP):
        CIDX[(a, b)] = CIDX[(b, a)] = c
    EYE3 = np.eye(3)


    # ------------------------------------------------------------------ tensors
    def tensor_from_apply(apply):
        """4th-order tensor C[i,j,k,l] from a function e -> C:e on symmetric matrices."""
        C = np.zeros((3, 3, 3, 3))
        for k in range(3):
            for l in range(3):
                e = np.zeros((3, 3))
                e[k, l] += 0.5
                e[l, k] += 0.5
                C[:, :, k, l] = apply(e)
        return C


    def cubic_C(c11, c12, c44):
        def ap(e):
            s = (c11 - c12) * np.diag(np.diag(e)) + c12 * np.trace(e) * EYE3
            off = 2 * c44 * (e - np.diag(np.diag(e)))
            return s + off
        return tensor_from_apply(ap)


    def hex_C(c11, c12, c13, c33, c44):
        def ap(e):
            s = np.zeros((3, 3))
            s[0, 0] = c11 * e[0, 0] + c12 * e[1, 1] + c13 * e[2, 2]
            s[1, 1] = c12 * e[0, 0] + c11 * e[1, 1] + c13 * e[2, 2]
            s[2, 2] = c13 * (e[0, 0] + e[1, 1]) + c33 * e[2, 2]
            s[1, 2] = s[2, 1] = 2 * c44 * e[1, 2]
            s[0, 2] = s[2, 0] = 2 * c44 * e[0, 2]
            s[0, 1] = s[1, 0] = (c11 - c12) * e[0, 1]
            return s
        return tensor_from_apply(ap)


    def rotate_C(C, R):
        return np.einsum('ia,jb,kc,ld,abcd->ijkl', R, R, R, R, C, optimize=True)


    def random_rotations(rng, n):
        q = rng.normal(size=(n, 4))
        q /= np.linalg.norm(q, axis=1, keepdims=True)
        a, b, c, d = q.T
        R = np.stack([np.stack([a*a+b*b-c*c-d*d, 2*(b*c-a*d), 2*(b*d+a*c)], -1),
                      np.stack([2*(b*c+a*d), a*a-b*b+c*c-d*d, 2*(c*d-a*b)], -1),
                      np.stack([2*(b*d-a*c), 2*(c*d+a*b), a*a-b*b-c*c+d*d], -1)], -2)
        return R


    def voigt(C):
        """6x6 Voigt matrix (engineering shear strains) from C[i,j,k,l]."""
        V = np.zeros((6, 6))
        for I, (i, j) in enumerate(COMP):
            for J, (k, l) in enumerate(COMP):
                V[I, J] = C[i, j, k, l] if k == l else C[i, j, k, l]  # engineering: gamma=2 eps, C_ijkl*2*1/2
        return V


    def sym6(M):
        """(..., 3, 3) -> (..., 6) in COMP order."""
        return np.stack([M[..., a, b] for a, b in COMP], -1)


    def full33(v):
        M = np.zeros(v.shape[:-1] + (3, 3))
        for c, (a, b) in enumerate(COMP):
            M[..., a, b] = v[..., c]
            M[..., b, a] = v[..., c]
        return M


    def dev33(M):
        return M - np.trace(M, axis1=-2, axis2=-1)[..., None, None] / 3 * EYE3


    # ------------------------------------------------------------------ face scheme (general: sigma = S + x A)
    def assemble(mask, S, Acoef, h, free_top=True, energy=None, want_B=True, active=(0, 1, 2)):
        """Rows of the discrete equilibrium equations.

        mask (n1,n2,n3) bool; S (n1,n2,n3,3,3) known stress part; Acoef (n1,n2,n3,3,3) coefficient of the unknown
        scalar x (cubic: x = theta, Acoef = K I; or x = p, Acoef = I).  Face (v, v+e_k):
          (sig_kk(w)-sig_kk(v))/h_k + sum_{j!=k} (sig_kj(v+e_j)+sig_kj(w+e_j)-sig_kj(v-e_j)-sig_kj(w-e_j))/(4 h_j) = 0.
        Free top: sig_k3 = 0 on x3 = 0 (ghost sig_k3(-1) = -sig_k3(0), k=1,2) and the half-cell anchor
          (2/h3) [ sig_33(v) + (h3/8) sum_j (sig_3j(v+e_j) - sig_3j(v-e_j))/h_j ] = 0.
        energy: list of (voxel, value, weight): rows weight*(x_v - value) = 0.
        Returns dict with sparse Amat (rows x nvox_grid), rhs, B (rows x 6*nvox_grid; rhs = B @ S6 + rhs_energy),
        row kinds, and the voxel used flags.
        """
        n1, n2, n3 = mask.shape
        ng = n1 * n2 * n3
        lin = np.arange(ng).reshape(mask.shape)
        S6 = sym6(S).reshape(ng, 6)
        A6 = sym6(Acoef).reshape(ng, 6)
        rows_i, rows_j, rows_v = [], [], []      # Amat triplets
        b_i, b_j, b_v = [], [], []               # B triplets
        rhs_list, kinds = [], []
        nrow = 0
        E = np.eye(3, dtype=int)
        I1, I2, I3 = np.meshgrid(np.arange(n1), np.arange(n2), np.arange(n3), indexing='ij')
        P = np.stack([I1, I2, I3], -1).reshape(-1, 3)

        def lookup(pos, comp):
            """voxel linear index and sign for stress component comp at positions pos; -1 if invalid."""
            inside = np.all((pos >= 0) & (pos < np.array([n1, n2, n3])), axis=1)
            idx = np.full(len(pos), -1)
            sign = np.ones(len(pos))
            ok = inside.copy()
            ok[inside] = mask[pos[inside, 0], pos[inside, 1], pos[inside, 2]]
            idx[ok] = lin[pos[ok, 0], pos[ok, 1], pos[ok, 2]]
            if free_top and comp in ((0, 2), (1, 2), (2, 0), (2, 1)):
                g = (pos[:, 2] == -1) & (pos[:, 0] >= 0) & (pos[:, 0] < n1) & (pos[:, 1] >= 0) & (pos[:, 1] < n2)
                g[g] = mask[pos[g, 0], pos[g, 1], 0]
                idx[g] = lin[pos[g, 0], pos[g, 1], 0]
                sign[g] = -1.0
            return idx, sign

        end_i, end_j = [], []                    # endpoint incidence (face endpoints, anchored voxels)

        def add_rows(terms, kind, n_end):
            nonlocal nrow
            # terms: list of (idx array, sign array, comp, coeff); all must be valid; the first n_end are endpoints
            valid = np.ones(len(terms[0][0]), bool)
            for idx, sg, comp, cf in terms:
                valid &= idx >= 0
            nv = int(valid.sum())
            if nv == 0:
                return
            r = nrow + np.arange(nv)
            rhs = np.zeros(nv)
            for t_, (idx, sg, comp, cf) in enumerate(terms):
                ii = idx[valid]
                c = cf * sg[valid]
                ci = CIDX[comp]
                if t_ < n_end:
                    end_i.append(r); end_j.append(ii)
                rows_i.append(r); rows_j.append(ii); rows_v.append(c * A6[ii, ci])
                rhs -= c * S6[ii, ci]
                if want_B:
                    b_i.append(r); b_j.append(6 * ii + ci); b_v.append(-c)
            rhs_list.append(rhs)
            kinds.extend([kind] * nv)
            nrow += nv

        for k in active:
            v = P
            w = P + E[k]
            terms = []
            iv, sv = lookup(v, (k, k)); iw, sw = lookup(w, (k, k))
            # the face itself must join two mapped voxels (no ghost for kk)
            iv[~np.all((v >= 0) & (v < [n1, n2, n3]), 1)] = -1
            terms.append((iw, sw, (k, k), 1.0 / h[k]))
            terms.append((iv, sv, (k, k), -1.0 / h[k]))
            # require mask at v and w for real
            okvw = (iv >= 0) & (iw >= 0)
            okvw &= np.all((w >= 0) & (w < [n1, n2, n3]), 1)
            for j in active:
                if j == k:
                    continue
                for base, sgn in ((v, 1), (w, 1), (v, -1), (w, -1)):
                    pos = base + sgn * E[j]
                    ii, ss = lookup(pos, (k, j))
                    terms.append((ii, ss, (k, j), sgn / (4.0 * h[j])))
            terms[0] = (np.where(okvw, terms[0][0], -1), terms[0][1], terms[0][2], terms[0][3])
            add_rows(terms, k, 2)
        if free_top:
            top = P[P[:, 2] == 0]
            terms = []
            it, st = lookup(top, (2, 2))
            terms.append((it, st, (2, 2), 2.0 / h[2]))
            for j in [a for a in active if a != 2]:
                for sgn in (1, -1):
                    ii, ss = lookup(top + sgn * E[j], (2, j))
                    # these are real voxels (no ghost: pos[:,2] == 0)
                    terms.append((ii, ss, (2, j), sgn * 2.0 / h[2] * h[2] / 8.0 / h[j]))
            add_rows(terms, 3, 1)
        Amat = sp.csr_matrix((np.concatenate(rows_v), (np.concatenate(rows_i), np.concatenate(rows_j))),
                             shape=(nrow, ng))
        Amat.eliminate_zeros()
        rhs = np.concatenate(rhs_list)
        B = None
        if want_B:
            B = sp.csr_matrix((np.concatenate(b_v), (np.concatenate(b_i), np.concatenate(b_j))), shape=(nrow, 6 * ng))
        kinds = np.array(kinds)
        # unknowns: endpoints of rows (face endpoints, anchored voxels).  For non-cubic data the unknown also enters
        # through transverse stencil voxels; a referenced voxel that is not an endpoint (map edge) is identified with
        # its nearest endpoint voxel (zero-order extrapolation of theta at the map boundary).  Cubic data never
        # reference such voxels (A_kj = 0 for k != j), so nothing changes there.
        Ej = np.unique(np.concatenate(end_j))
        U0 = np.zeros(ng, bool); U0[Ej] = True
        if energy:
            for v_, _, _ in energy:
                U0[lin[v_]] = True
        referenced = np.asarray((abs(Amat) > 0).sum(0)).ravel() > 0
        outside = np.where(referenced & ~U0)[0]
        merged = 0
        if len(outside):
            from scipy.spatial import cKDTree
            inU = np.where(U0)[0]
            tree = cKDTree(P[inU].astype(float))
            _, nearest = tree.query(P[outside].astype(float))
            target = np.arange(ng); target[outside] = inU[nearest]
            Pm = sp.csr_matrix((np.ones(ng), (np.arange(ng), target)), shape=(ng, ng))
            Amat = (Amat @ Pm).tocsr()
            merged = len(outside)
        if energy:
            er, ec, ev, erhs = [], [], [], []
            for t, (vox, val, wt) in enumerate(energy):
                er.append(nrow + t); ec.append(lin[vox]); ev.append(wt); erhs.append(wt * val)
            Ae = sp.csr_matrix((ev, (er, ec)), shape=(nrow + len(energy), ng))
            Amat = sp.vstack([Amat, Ae[nrow:]]).tocsr()
            rhs = np.concatenate([rhs, erhs])
            kinds = np.concatenate([kinds, np.full(len(energy), 4)])
            if want_B:
                B = sp.vstack([B, sp.csr_matrix((len(energy), 6 * ng))]).tocsr()
        used = np.asarray(abs(Amat).sum(0)).ravel() > 0
        return dict(A=Amat, rhs=rhs, B=B, kinds=kinds, used=used, shape=mask.shape, ng=ng, merged=merged)


    def solve_ls(sys_, gauge_unanchored=True):
        """Least squares on used voxels.  For graph-structured systems (cubic) the unanchored components
        are reported and gauge-fixed to zero mean.  Returns x on the grid (nan where unused) and info."""
        A = sys_['A'][:, sys_['used']]
        kinds = sys_['kinds']
        n = A.shape[1]
        N = (A.T @ A).tocsr()
        # components through face rows
        F = A[kinds < 3]
        adj = (abs(F.T) @ abs(F)).tocsr()
        ncomp, lab = connected_components(adj, directed=False)
        anch_rows = A[kinds >= 3]
        anchored = np.zeros(ncomp, bool)
        if anch_rows.shape[0]:
            touched = np.asarray(abs(anch_rows).sum(0)).ravel() > 0
            anchored[np.unique(lab[touched])] = True
        G = None
        if gauge_unanchored and (~anchored).any():
            cols = []
            for c in np.where(~anchored)[0]:
                m = (lab == c).astype(float)
                cols.append(m / np.sqrt(m.sum()))
            G = sp.csr_matrix(np.array(cols))
            N = N + (G.T @ G) * float(N.diagonal().mean())
        lu = spla.splu(N.tocsc())
        x = lu.solve(A.T @ sys_['rhs'])
        out = np.full(sys_['ng'], np.nan)
        out[sys_['used']] = x
        return out.reshape(sys_['shape']), dict(lu=lu, A=A, ncomp=ncomp, anchored=anchored, lab=lab,
                                                 resid=A @ x - sys_['rhs'])


    def variance_of(sys_, info, targets, Sigma_s, sigma_energy=None):
        """Exact variance of the least-squares estimate at target grid voxels for noise in S with per-voxel
        6x6 covariance Sigma_s (array (ng,6,6) or (6,6)), plus independent energy-anchor noise."""
        used_idx = np.where(sys_['used'])[0]
        pos = {g: i for i, g in enumerate(used_idx)}
        A, lu, B = info['A'], info['lu'], sys_['B']
        out = []
        for t in targets:
            e = np.zeros(A.shape[1]); e[pos[t]] = 1.0
            z = lu.solve(e)
            y = A @ z                       # sensitivity of x_t to each row's rhs
            cs = (B.T @ y).reshape(-1, 6)   # sensitivity to each S component
            if Sigma_s.ndim == 2:
                var = np.einsum('ia,ab,ib->', cs, Sigma_s, cs)
            else:
                var = np.einsum('ia,iab,ib->', cs, Sigma_s, cs)
            if sigma_energy is not None:
                ye = y[sys_['kinds'] == 4]
                var += np.sum(ye ** 2 * np.asarray(sigma_energy) ** 2)
            out.append(var)
        return np.array(out)


    def sigma_eta_iso(sig=1.0):
        """Covariance (6x6, COMP order) of isotropic Gaussian deviatoric noise with off-diagonal std sig."""
        S = np.zeros((6, 6))
        S[:3, :3] = -2.0 / 3
        np.fill_diagonal(S[:3, :3], 4.0 / 3)
        S[3, 3] = S[4, 4] = S[5, 5] = 1.0
        return S * sig ** 2


    def sample_eta_iso(rng, shape, sig=1.0):
        G = rng.normal(size=shape + (3, 3)) * sig / np.sqrt(2)
        M = G + np.swapaxes(G, -1, -2)            # off-diagonal var sig^2, diagonal var 2 sig^2
        return dev33(M)                            # diagonal var 4/3 sig^2


    # ------------------------------------------------------------------ periodic bulk symbol
    def bulk_symbol_variance(Sigma_s, h=(1, 1, 1), n=96):
        xi = (np.arange(n) + 0.5) / n * 2 * np.pi - np.pi
        X = np.meshgrid(xi, xi, xi, indexing='ij')
        u = [2 * np.sin(X[k] / 2) / h[k] for k in range(3)]
        w = [np.sin(X[k]) / h[k] for k in range(3)]
        u2 = u[0] ** 2 + u[1] ** 2 + u[2] ** 2
        m = np.zeros(X[0].shape + (6,))
        for c, (a, b) in enumerate(COMP):
            Wab = w[a] * w[b] + ((u[a] ** 2 - w[a] ** 2) if a == b else 0)
            m[..., c] = Wab / u2 * (1 if a == b else 2)
        return float(np.einsum('...a,ab,...b->...', m, Sigma_s, m).mean())


    # ------------------------------------------------------------------ Q1 finite elements
    def q1_B(xi, eta, zeta, h):
        """6x24 strain-displacement matrix (engineering shear, COMP order) at a point of a voxel element."""
        nodes = np.array([[i, j, k] for k in (0, 1) for j in (0, 1) for i in (0, 1)])   # local node order
        s = 2 * nodes - 1
        dN = np.zeros((8, 3))
        for a in range(8):
            sx, sy, sz = s[a]
            dN[a, 0] = sx * (1 + sy * eta) * (1 + sz * zeta) / 8 * 2 / h[0]
            dN[a, 1] = sy * (1 + sx * xi) * (1 + sz * zeta) / 8 * 2 / h[1]
            dN[a, 2] = sz * (1 + sx * xi) * (1 + sy * eta) / 8 * 2 / h[2]
        B = np.zeros((6, 24))
        for a in range(8):
            B[0, 3*a] = dN[a, 0]; B[1, 3*a+1] = dN[a, 1]; B[2, 3*a+2] = dN[a, 2]
            B[3, 3*a+1] = dN[a, 2]; B[3, 3*a+2] = dN[a, 1]       # gamma_23
            B[4, 3*a] = dN[a, 2]; B[4, 3*a+2] = dN[a, 0]         # gamma_13
            B[5, 3*a] = dN[a, 1]; B[5, 3*a+1] = dN[a, 0]         # gamma_12
        return B, nodes


    def fe_solve(Cvoigt, eig6, h=(1.0, 1.0, 1.0), traction_top=None, tol=1e-11):
        """Linear elasticity on an (N1,N2,N3) voxel mesh, axis 3 = depth (node layer 0 = free top surface).
        Cvoigt (N1,N2,N3,6,6); eig6 eigenstrain (N1,N2,N3,6) in engineering Voigt; bottom node layer clamped,
        other faces traction-free except traction_top (N1,N2) normal pressure (positive = pushing into the body,
        i.e. force in +x3) on the top faces.  Returns centroid total strain (engineering Voigt) per element."""
        N1, N2, N3 = Cvoigt.shape[:3]
        nn = np.array([N1 + 1, N2 + 1, N3 + 1])
        gp = np.array([-1, 1]) / np.sqrt(3)
        Bs = []
        for zz in gp:
            for yy in gp:
                for xx in gp:
                    Bg, nodes = q1_B(xx, yy, zz, h)
                    Bs.append(Bg)
        Bs = np.array(Bs)                                  # (8,6,24)
        vol = h[0] * h[1] * h[2] / 8.0
        Ce = Cvoigt.reshape(-1, 6, 6)
        Ke = np.einsum('gai,eab,gbj->eij', Bs, Ce, Bs, optimize=True) * vol     # (ne,24,24)
        sig_eig = np.einsum('eab,eb->ea', Ce, eig6.reshape(-1, 6))
        fe = np.einsum('gai,ea->ei', Bs, sig_eig) * vol                         # (ne,24)
        E1, E2, E3 = np.meshgrid(np.arange(N1), np.arange(N2), np.arange(N3), indexing='ij')
        E = np.stack([E1.ravel(), E2.ravel(), E3.ravel()], -1)
        _, nodes = q1_B(0, 0, 0, h)
        nid = lambda p: (p[..., 0] * nn[1] + p[..., 1]) * nn[2] + p[..., 2]
        enodes = nid(E[:, None, :] + nodes[None, :, :])                       # (ne,8)
        edof = (3 * enodes[:, :, None] + np.arange(3)).reshape(-1, 24)
        ndof = 3 * nn.prod()
        I = np.repeat(edof, 24, axis=1).ravel()
        J = np.tile(edof, (1, 24)).ravel()
        K = sp.csr_matrix((Ke.ravel(), (I, J)), shape=(ndof, ndof))
        f = np.bincount(edof.ravel(), weights=fe.ravel(), minlength=ndof)
        if traction_top is not None:
            # top faces: node layer 0; each element's 4 top nodes get t*h1*h2/4 in +x3
            for a in range(8):
                if nodes[a, 2] == 0:
                    ids = nid(np.stack([E1[:, :, 0] + nodes[a, 0], E2[:, :, 0] + nodes[a, 1],
                                        np.zeros_like(E1[:, :, 0])], -1))
                    np.add.at(f, 3 * ids.ravel() + 2, (traction_top * h[0] * h[1] / 4).ravel())
        # clamp bottom node layer
        allnodes = np.arange(nn.prod())
        nz = allnodes % nn[2]
        fixed = np.concatenate([3 * allnodes[nz == N3] + c for c in range(3)])
        free = np.setdiff1d(np.arange(ndof), fixed)
        Kf = K[free][:, free].tocsr()
        ff = f[free]
        try:
            import pyamg
            ml = pyamg.smoothed_aggregation_solver(Kf, B=None, symmetry='symmetric', max_coarse=500)
            M = ml.aspreconditioner()
        except Exception:
            d = Kf.diagonal()
            M = sp.diags(1 / d)
        uf, info = spla.cg(Kf, ff, M=M, rtol=tol, maxiter=20000)
        assert info == 0, info
        u = np.zeros(ndof); u[free] = uf
        Bc, _ = q1_B(0, 0, 0, h)
        eps = np.einsum('ai,ei->ea', Bc, u[edof]).reshape(N1, N2, N3, 6)
        res = np.linalg.norm(Kf @ uf - ff) / np.linalg.norm(ff)
        return eps, res


    def eng_to_tensor(v6):
        """engineering Voigt (COMP order, gamma = 2 eps) -> 3x3 tensor"""
        t = v6.copy()
        t[..., 3:] /= 2
        return full33(t)


    def tensor_to_eng(M):
        v = sym6(M)
        v[..., 3:] *= 2
        return v


def _rms(a):
    return float(np.sqrt(np.mean(np.asarray(a) ** 2)))


def _box(W, D, h=(1., 1., 1.), free_top=True, energy=None, sigE=None, W2=None, active=(0, 1, 2)):
    """exact per-depth std of the least-squares p at the central column, isotropic deviatoric noise, units 2 mu sigma_e"""
    W2 = (W if W2 is None else W2) if 1 in active else 1
    shape = (W, W2, D)
    S = np.zeros(shape + (3, 3)); A = np.broadcast_to(np.eye(3), shape + (3, 3)).copy()
    sysd = assemble(np.ones(shape, bool), S, A, h, free_top=free_top, energy=energy, active=active)
    x, info = solve_ls(sysd)
    lin = np.arange(np.prod(shape)).reshape(shape)
    c1, c2 = W // 2, W2 // 2
    ks = [k for k in range(D) if sysd['used'][lin[c1, c2, k]]]
    var = variance_of(sysd, info, [lin[c1, c2, k] for k in ks], sigma_eta_iso(1.0), sigma_energy=sigE)
    return np.array(ks), np.sqrt(var), info


def N1():
    print("N1  periodic bulk: per-voxel variance of the least-squares p (units (2 mu sigma_e)^2)")
    S = sigma_eta_iso(1.0)
    v3 = [bulk_symbol_variance(S, n=n) for n in (32, 64)]
    print("     3-D: %.5f (32^3 points), %.5f (64^3 points)  -> std %.4f" % (v3[0], v3[1], np.sqrt(v3[1])))
    # plane problem: fields independent of x2 -> 2-D symbol on (xi1, xi3)
    n = 512
    xi = (np.arange(n) + 0.5) / n * 2 * np.pi - np.pi
    X1, X3 = np.meshgrid(xi, xi, indexing='ij')
    u = {0: 2 * np.sin(X1 / 2), 2: 2 * np.sin(X3 / 2)}
    w = {0: np.sin(X1), 2: np.sin(X3)}
    u2 = u[0] ** 2 + u[2] ** 2
    m = np.zeros(X1.shape + (6,))
    for c, (a, b) in enumerate(COMP):
        if a == 1 or b == 1:
            continue
        Wab = w[a] * w[b] + ((u[a] ** 2 - w[a] ** 2) if a == b else 0)
        m[..., c] = Wab / u2 * (1 if a == b else 2)
    v2 = float(np.einsum('...a,ab,...b->...', m, S, m).mean())
    print("     2-D plane problem: %.5f -> std %.4f" % (v2, np.sqrt(v2)))
    print("     pointwise plane-stress formula p = -s33: variance 4/3 -> std %.4f" % np.sqrt(4 / 3))
    return v3[1], v2


def N2():
    print("N2  half-space with free top: exact std of p at the central column (units 2 mu sigma_e)")
    rows = []
    for label, kw, sel in [
            ("3-D W=33 D=16", dict(W=33, D=16), (0, 1, 3, 7, 14, 15)),
            ("3-D W=17 D=48", dict(W=17, D=48), (0, 1, 3, 7, 15, 31, 46, 47)),
            ("plane W=33 D=48", dict(W=33, D=48, active=(0, 2)), (0, 1, 3, 7, 15, 31, 46)),
            ("3-D W=17 D=48 h3=2h", dict(W=17, D=48, h=(1., 1., 2.)), (0, 1, 3, 7, 15, 31, 46)),
            ("3-D W=17 D=48 h3=h/2", dict(W=17, D=48, h=(1., 1., .5)), (0, 1, 3, 7, 15, 31, 46)),
            ("narrow W=3 D=200", dict(W=3, D=200), (0, 3, 10, 30, 100, 198)),
            ("narrow W=5 D=200", dict(W=5, D=200), (0, 3, 10, 30, 100, 198)),
            ("narrow W=9 D=200", dict(W=9, D=200), (0, 3, 10, 30, 100, 198)),
            ("3 slices W=33 D=160", dict(W=33, D=160, W2=3), (0, 5, 10, 40, 80, 150)),
            ("5 slices W=33 D=160", dict(W=33, D=160, W2=5), (0, 5, 10, 40, 80, 150)),
            ("9 slices W=33 D=160", dict(W=33, D=160, W2=9), (0, 5, 10, 40, 80, 150))]:
        ks, sd, _ = _box(**kw)
        print("     %-22s " % label + " ".join("k=%d:%.3f" % (ks[i], sd[i]) for i in sel if i < len(ks)))
        rows.append((label, ks, sd))
    # narrow-map law: excess variance per layer ~ 2/(W-2)^3
    for label, ks, sd in rows:
        if label.startswith("narrow W=5") or label.startswith("narrow W=9"):
            W = int(label.split("W=")[1].split()[0])
            slope = (sd[198] ** 2 - sd[100] ** 2) / (ks[198] - ks[100])
            print("     %s: excess variance per layer %.4f; 2/(W-2)^3 = %.4f" % (label, slope, 2 / (W - 2) ** 3))
    print("     direct vertical integration, exact: Var = 4/3 + (h3/h)^2 (n - 3/16):",
          " ".join("n=%d:%.3f" % (n, np.sqrt(4 / 3 + n - 3 / 16)) for n in (1, 3, 7, 15, 31, 100)))
    print("     no free surface, m energy-scan voxels with error sigE (p units), W=17 D=32, deep voxels:")
    rng = np.random.default_rng(0)
    W, D = 17, 32
    for m in (1, 4, 16):
        out = []
        for sigE in (0.5, 1.0, 2.0):
            vox = [tuple(int(t) for t in (rng.integers(2, W - 2), rng.integers(2, W - 2), rng.integers(2, D - 2)))
                   for _ in range(m)]
            ks, sd, info = _box(W, D, free_top=False, energy=[(v, 0.0, 1.0 / sigE) for v in vox], sigE=[1.0] * m)
            out.append("sigE=%.1f: %.3f" % (sigE, sd[list(ks).index(15)]))
        print("       m=%2d  " % m + "  ".join(out))


def N3():
    print("N3  smooth traction-free equilibrium field (Maxwell stress functions x3^2 g_i): convergence")
    try:
        import sympy as sy
    except ImportError:
        print("     sympy not available: skipped")
        return
    x1, x2, x3 = sy.symbols('x1 x2 x3', real=True)
    R_ = sy.Rational
    g = [sy.exp(-((x1 - R_(9, 20)) ** 2 + (x2 - R_(1, 2)) ** 2) * 25 - (x3 - R_(1, 4)) ** 2 * R_(100, 3)),
         sy.exp(-((x1 - R_(11, 20)) ** 2 + (x2 - R_(2, 5)) ** 2) * 20 - (x3 - R_(7, 20)) ** 2 * 25) * (1 + x1),
         sy.exp(-((x1 - R_(1, 2)) ** 2 + (x2 - R_(11, 20)) ** 2) * R_(100, 3) - (x3 - R_(3, 10)) ** 2 * 20) * (x2 - R_(3, 10))]
    phi = [x3 ** 2 * gi for gi in g]
    d = sy.diff
    sig = sy.zeros(3, 3)
    sig[0, 0] = d(phi[2], x2, 2) + d(phi[1], x3, 2)
    sig[1, 1] = d(phi[0], x3, 2) + d(phi[2], x1, 2)
    sig[2, 2] = d(phi[1], x1, 2) + d(phi[0], x2, 2)
    sig[1, 2] = sig[2, 1] = -d(phi[0], x2, x3)
    sig[0, 2] = sig[2, 0] = -d(phi[1], x1, x3)
    sig[0, 1] = sig[1, 0] = -d(phi[2], x1, x2)
    xs = [x1, x2, x3]
    div = [sy.expand(sum(d(sig[i, j], xs[j]) for j in range(3))) for i in range(3)]
    check(all(sy.simplify(dv) == 0 for dv in div), "div(inc Phi) = 0 symbolically (rational exponents)")
    check(all(sy.simplify(sig[i, 2].subs(x3, 0)) == 0 for i in range(3)), "traction sigma e3 = 0 on x3 = 0")
    f = sy.lambdify((x1, x2, x3), sig, 'numpy')
    gl, gw = np.polynomial.legendre.leggauss(3)

    def voxel_avg(N, D):
        h = 1.0 / N
        c = (np.arange(N) + .5) * h; cz = (np.arange(D) + .5) * h
        acc = 0
        for a, wa in zip(gl, gw):
            for b, wb in zip(gl, gw):
                for cc, wc in zip(gl, gw):
                    X1, X2, X3 = np.meshgrid(c + a * h / 2, c + b * h / 2, cz + cc * h / 2, indexing='ij')
                    M = f(X1, X2, X3)
                    M = np.stack([np.stack([np.broadcast_to(np.asarray(M[i][j], float), X1.shape) for j in range(3)], -1)
                                  for i in range(3)], -2)
                    acc = acc + wa * wb * wc / 8 * M
        return acc, h
    errs = []
    for N in (10, 20, 40):
        D = int(0.7 * N)
        sigv, h = voxel_avg(N, D)
        S = dev33(sigv); P = np.trace(sigv, axis1=-2, axis2=-1) / 3
        sysd = assemble(np.ones(S.shape[:3], bool), S, np.broadcast_to(np.eye(3), S.shape).copy(), (h, h, h))
        p, info = solve_ls(sysd)
        m = ~np.isnan(p)
        inner = np.zeros_like(m); inner[1:-1, 1:-1, :-1] = True
        e = (p - P)[m & inner]
        errs.append(_rms(e))
        print("     N=%3d  rms p %.3e  rms err (least squares) %.3e  max %.3e | pointwise plane stress rms err %.3e"
              % (N, _rms(P[m & inner]), _rms(e), abs(e).max(), _rms((-S[..., 2, 2] - P)[m & inner])))
    check(errs[1] / errs[2] > 3.5 and errs[0] / errs[1] > 3.5, "second-order convergence (error ratios %.2f, %.2f)"
          % (errs[0] / errs[1], errs[1] / errs[2]))


# ---------------------------------------------------------------- synthetic finite-element polycrystal (T5)
CU_F = (168.4, 121.4, 75.4)            # Cu-like cubic set, GPa (illustrative; Zener ratio 3.2)
ZN_F = (163.0, 30.6, 48.1, 60.3, 39.4)  # Zn, Ledbetter 1977 averages (C11, C12, C13, C33, C44), GPa


class Poly:
    def __init__(self, N=(24, 24, 16), nseed=10, seed=11):
        rng = np.random.default_rng(seed)
        self.N = N
        self.seeds = rng.uniform([0, 0, 0], N, size=(nseed, 3))
        self.X = np.stack(np.meshgrid(*(np.arange(n) + .5 for n in N), indexing='ij'), -1)
        self.grain = np.argmin(((self.X[..., None, :] - self.seeds) ** 2).sum(-1), -1)
        self.R = random_rotations(rng, nseed)

    def eig(self, smooth=True):
        X = self.X; N1, N2, N3 = self.N
        c1, c2 = N1 / 2, N2 / 2
        eig = np.zeros(self.N + (3, 3))
        if smooth:
            f = np.exp(-((X[..., 0] - c1) ** 2 + (X[..., 1] - c2) ** 2) / (2 * 5.0 ** 2)) * np.exp(-(X[..., 2] / 2.0) ** 2)
            eig += 1e-3 * f[..., None, None] * np.eye(3)                       # implanted-layer swelling
            gg = np.exp(-((X[..., 0] - 0.375 * N1) ** 2 / 8 + (X[..., 1] - 0.625 * N2) ** 2 / 6 + (X[..., 2] - N3 / 2) ** 2 / 6))
            eig[..., 0, 2] += 2e-3 * gg; eig[..., 2, 0] += 2e-3 * gg            # plastic-like shear eigenstrain
            q = np.exp(-((X[..., 0] - 0.67 * N1) ** 2 + (X[..., 1] - 0.375 * N2) ** 2 + (X[..., 2] - 0.56 * N3) ** 2) / 4.0)
            eig += 0.7e-3 * q[..., None, None] * np.eye(3)                     # buried misfit inclusion
        else:
            layer = (X[..., 2] < 3) & (((X[..., 0] - c1) ** 2 + (X[..., 1] - c2) ** 2) < 6 ** 2)
            eig[layer] += 1e-3 * np.eye(3)
            blob = ((X[..., 0] - 0.35 * N1) / 3) ** 2 + ((X[..., 1] - 0.6 * N2) / 2.5) ** 2 + ((X[..., 2] - N3 / 2) / 2.5) ** 2 < 1
            eig[blob, 0, 2] += 2e-3; eig[blob, 2, 0] += 2e-3
        return eig

    def forward(self, kind='cubic', r=2, smooth=True, traction=None):
        C0 = cubic_C(*CU_F) if kind == 'cubic' else hex_C(*ZN_F)
        Cg = np.array([rotate_C(C0, Rr) for Rr in self.R])
        CVg = np.array([voigt(C) for C in Cg])
        rep = lambda a: np.repeat(np.repeat(np.repeat(a, r, 0), r, 1), r, 2)
        eig = self.eig(smooth)
        trc = None if traction is None else np.repeat(np.repeat(traction, r, 0), r, 1)
        eps6, res = fe_solve(rep(CVg[self.grain]), rep(tensor_to_eng(eig)), (1.0 / r,) * 3, traction_top=trc)
        N1, N2, N3 = self.N
        eps = eng_to_tensor(eps6).reshape(N1, r, N2, r, N3, r, 3, 3).mean(axis=(1, 3, 5))   # voxel averages
        eel = eps - eig
        return dict(eel=eel, Cv=Cg[self.grain], eig=eig, res=res, theta=np.trace(eel, axis1=-2, axis2=-1))


def _build(F, mask, assumed='cubic', free_top=True, noise=0.0, seed=1, energy=None):
    Cv = F['Cv']; e = dev33(F['eel'])
    if noise:
        e = e + sample_eta_iso(np.random.default_rng(seed), e.shape[:3], noise)
    Ct = np.einsum('...ijkl,...kl->...ij', Cv, e)
    CI = np.einsum('...ijkl,kl->...ij', Cv, np.eye(3))
    if assumed == 'cubic':           # sigma = dev(C:e') + K theta I
        K = np.trace(CI, axis1=-2, axis2=-1) / 9
        S = dev33(Ct); A = K[..., None, None] * np.eye(3)
    else:                            # exact general model: sigma = C:e' + theta (C:I)/3
        S = Ct; A = CI / 3
    return assemble(mask, S, A, (1., 1., 1.), free_top=free_top, energy=energy), e


def _sigma_s(F):
    Cv = F['Cv']
    M = np.zeros(Cv.shape[:3] + (6, 6))
    for c, (a, b) in enumerate(COMP):
        E = np.zeros((3, 3)); E[a, b] = 1; E[b, a] = 1
        M[..., :, c] = sym6(dev33(np.einsum('...ijkl,kl->...ij', Cv, E)))
    return np.einsum('...ac,cd,...bd->...ab', M, sigma_eta_iso(1.0), M).reshape(-1, 6, 6)


def _solve_with(info, sys_):
    x = info['lu'].solve(info['A'].T @ sys_['rhs'])
    out = np.full(sys_['ng'], np.nan); out[sys_['used']] = x
    return out.reshape(sys_['shape']), x


def N4():
    print("N4  finite-element polycrystal (Q1, voxel averages from a 2x refined mesh; Cu-like cubic grains)")
    t0 = time.time()
    P_ = Poly()
    N1, N2, N3 = P_.N
    F = P_.forward('cubic')
    theta = F['theta']
    mask = np.zeros(P_.N, bool); mask[3:21, 3:21, 0:13] = True
    inner = np.zeros_like(mask); inner[4:20, 4:20, 0:12] = True
    sysd, _ = _build(F, mask)
    th0, info0 = solve_ls(sysd)
    m = inner & ~np.isnan(th0)
    print("     FE relative residual %.1e; 12-grain map 18x18x13 voxels [%.0fs]" % (F['res'], time.time() - t0))
    print("     B0 noise-free: rms theta %.2e, rms error %.2e, max %.2e" % (_rms(theta[m]), _rms((th0 - theta)[m]),
                                                                         abs(th0 - theta)[m].max()))
    errs = []
    for sd in range(5):
        sysn, _ = _build(F, mask, noise=1e-4, seed=100 + sd)
        thn, _ = _solve_with(info0, sysn)
        errs.append((thn - th0)[m])
    lin = np.arange(N1 * N2 * N3).reshape(P_.N)
    targets = [lin[i, j, k] for i in (6, 11, 16) for j in (7, 12, 17) for k in (0, 3, 7, 11)]
    pv = variance_of(sysd, info0, targets, _sigma_s(F) * 1e-8)
    emp, pred = _rms(np.array(errs)), float(np.sqrt(pv.mean()))
    print("     B1 deviatoric noise 1e-4 (shear std): empirical rms noise error %.2e, predicted by exact variances %.2e"
          % (emp, pred))
    check(abs(emp / pred - 1) < 0.15, "noise error matches the exact variance prediction within 15%")
    sysn, en = _build(F, mask, noise=1e-4, seed=7)
    thn, _ = _solve_with(info0, sysn)
    K = (CU_F[0] + 2 * CU_F[1]) / 3
    ps = -dev33(np.einsum('...ijkl,...kl->...ij', F['Cv'], en))[..., 2, 2] / K
    # vertical integration down each column using only z-face and anchor rows
    A = info0['A'].tocsr(); kinds = sysd['kinds']; rhs = sysn['rhs']
    used_idx = np.where(sysd['used'])[0]
    di = np.full(theta.shape, np.nan)
    start, zmap = {}, {}
    for r_ in np.where(kinds == 3)[0]:
        c = A.indices[A.indptr[r_]:A.indptr[r_ + 1]]; v = A.data[A.indptr[r_]:A.indptr[r_ + 1]]
        start[used_idx[c[0]]] = rhs[r_] / v[0]
    for r_ in np.where(kinds == 2)[0]:
        c = A.indices[A.indptr[r_]:A.indptr[r_ + 1]]; v = A.data[A.indptr[r_]:A.indptr[r_ + 1]]
        gg = used_idx[c]; dn = np.argmax(gg % N3); up = np.argmin(gg % N3)
        zmap[gg[up]] = (gg[dn], rhs[r_] / v[dn])
    for g0, x in start.items():
        gq = g0; di.flat[gq] = x
        while gq in zmap:
            dn, inc = zmap[gq]; x = x + inc; gq = dn; di.flat[gq] = x
    print("     B2 rms error by depth, noise 1e-4:   least squares | pointwise -s33/K | vertical integration")
    for k in (0, 2, 4, 7, 10, 11):
        mk = inner[..., k]
        print("        k=%2d   %.2e | %.2e | %.2e   (rms theta %.2e)" % (
            k, _rms((thn - theta)[..., k][mk]), _rms((ps - theta)[..., k][mk]), _rms((di - theta)[..., k][mk]),
            _rms(theta[..., k][mk])))
    tstar = np.trace(F['eig'], axis1=-2, axis2=-1)
    sw = inner & (tstar > 1e-3)
    print("     B3 swelling map (voxels with theta* > 1e-3): theta* mean %.2e; theta_lat - theta_rec mean %.2e; "
          "rms deviation %.2e (noise-free), %.2e (noise 1e-4)" % (tstar[sw].mean(), (theta + tstar - th0)[sw].mean(),
                                                                _rms((theta - th0)[sw]), _rms((theta - thn)[sw])))

    def resid2(sys_):
        x = info0['lu'].solve(info0['A'].T @ sys_['rhs'])
        return float(np.sum((info0['A'] @ x - sys_['rhs']) ** 2))
    zero = dict(eel=np.zeros_like(F['eel']), Cv=F['Cv'])
    noise_only = np.mean([resid2(_build(zero, mask, noise=1e-4, seed=300 + i)[0]) for i in range(5)])
    r_clean, r_noisy = resid2(sysd) / noise_only, resid2(sysn) / noise_only
    print("     C  consistency statistic R^2 = residual^2 / noise-only expectation: noise-free data %.3f, data + noise %.3f"
          % (r_clean, r_noisy))
    # V1: two unmapped layers
    mask1 = mask.copy(); mask1[:, :, 5:7] = False
    sys1, _ = _build(F, mask1, noise=1e-4, seed=5)
    th1, info1 = solve_ls(sys1)
    lab = np.full(sys1['ng'], -1); lab[sys1['used']] = info1['lab']; lab = lab.reshape(P_.N)
    anch = info1['anchored']
    bur_all = (lab >= 0) & ~anch[np.maximum(lab, 0)]
    bur = bur_all & inner
    first = tuple(int(t) for t in np.argwhere(bur_all)[0])
    d1 = (th1 - th1[first] - theta)[bur]
    print("     V1 layers 5-6 unmapped: %d components, anchored %s; buried block with an arbitrary gauge (theta=0 at %s): "
          "offset %.2e (undetermined), rms about the offset %.2e" % (info1['ncomp'], list(anch), first, d1.mean(),
                                                                    _rms(d1 - d1.mean())))
    check(info1['ncomp'] == 2 and list(anch).count(False) == 1, "V1: one unanchored component (the buried block)")
    vE = (12, 12, 10)
    for sigE in (1e-4, 2e-4):
        errE = np.random.default_rng(9).normal() * sigE
        sys1e, _ = _build(F, mask1, noise=1e-4, seed=5, energy=[(vE, theta[vE] + errE, 1e-4 / sigE)])
        th1e, _ = solve_ls(sys1e)
        print("        + one energy-scan voxel %s with theta error %.1e: buried-block mean offset %.2e, rms error %.2e"
              % (vE, errE, np.mean((th1e - theta)[bur]), _rms((th1e - theta)[bur])))
    # V2: loaded surface patch
    trac = np.zeros((N1, N2)); trac[9:15, 9:15] = 0.2
    F2 = P_.forward('cubic', traction=trac)
    sys2, _ = _build(F2, mask, noise=1e-4, seed=3)
    th2, x2 = _solve_with(info0, sys2)
    e2 = th2 - F2['theta']
    under = np.zeros_like(inner); under[9:15, 9:15, :] = True
    res = info0['A'] @ x2 - sys2['rhs']
    ar = np.where(sysd['kinds'] == 3)[0]
    rr = np.full(sysd['ng'], np.nan)
    cols = info0['A'][ar].tocsr()
    for i_, r_ in enumerate(ar):
        rr[used_idx[cols.indices[cols.indptr[i_]]]] = res[r_]
    rr = rr.reshape(P_.N)[..., 0]
    patch = np.zeros((N1, N2), bool); patch[9:15, 9:15] = True
    ok = ~np.isnan(rr)
    zs = rr[patch & ok].mean() / (rr[ok & ~patch].std() / np.sqrt((patch & ok).sum()))
    print("     V2 0.2 GPa pressure on a 6x6 patch, analysed as free: rms error under the patch "
          + " ".join("k%d:%.1e" % (k, _rms(e2[..., k][under[..., k] & inner[..., k]])) for k in (0, 2, 5, 10))
          + "; elsewhere %.1e" % _rms(e2[inner & ~under]))
    print("        anchor-row residual: mean under patch %.2e, elsewhere %.2e +- %.2e; z-score %.1f; global R^2 %.2f"
          % (rr[patch & ok].mean(), rr[ok & ~patch].mean(), rr[ok & ~patch].std(), zs,
             float(np.sum(res ** 2)) / noise_only))
    check(abs(zs) > 5, "V2: the loaded patch is flagged by the anchor-row residual map (|z| > 5)")
    # V3: hexagonal Zn
    F3 = P_.forward('hex')
    zero3 = dict(eel=np.zeros_like(F3['eel']), Cv=F3['Cv'])

    def noise_only_for(model):
        vals = []
        for i in range(4):
            sz, _ = _build(zero3, mask, assumed=model, noise=1e-4, seed=500 + i)
            A_ = sz['A'][:, sz['used']]
            lu_ = spla.splu((A_.T @ A_).tocsc())
            x_ = lu_.solve(A_.T @ sz['rhs'])
            vals.append(float(np.sum((A_ @ x_ - sz['rhs']) ** 2)))
        return np.mean(vals)
    no_c, no_h = noise_only_for('cubic'), noise_only_for('hex')
    for noise in (0.0, 1e-4):
        s3, _ = _build(F3, mask, noise=noise, seed=4)
        th3, i3 = solve_ls(s3)
        s3b, _ = _build(F3, mask, assumed='hex', noise=noise, seed=4)
        th3b, i3b = solve_ls(s3b, gauge_unanchored=False)
        s3c, _ = _build(F3, mask, assumed='hex', noise=noise, seed=4, free_top=False)
        Ac = s3c['A'][:, s3c['used']]
        Nc = (Ac.T @ Ac).tocsc()
        xc = spla.splu(Nc).solve(Ac.T @ s3c['rhs'])
        th3c = np.full(s3c['ng'], np.nan); th3c[s3c['used']] = xc; th3c = th3c.reshape(P_.N)
        ev = np.sort(spla.eigsh(Nc, k=2, sigma=0, which='LM', return_eigenvectors=False))
        print("     V3 Zn grains, noise %.0e (rms theta %.2e):" % (noise, _rms(F3['theta'][inner])))
        print("        analysed as cubic: rms err %.2e, R^2 %.2f | exact hexagonal model: rms err %.2e, R^2 %.2f"
              % (_rms((th3 - F3['theta'])[inner]), float(np.sum(i3['resid'] ** 2)) / no_c,
                 _rms((th3b - F3['theta'])[inner]), float(np.sum(i3b['resid'] ** 2)) / no_h))
        print("        exact model, NO free surface and NO anchor (interface pinning only): rms err %.2e, mean offset %.2e;"
              " two smallest eigenvalues of the normal matrix %.3g, %.3g" % (
                  _rms((th3c - F3['theta'])[inner]), np.nanmean((th3c - F3['theta'])[inner]), ev[0], ev[1]))
    s0c, _ = _build(F, mask, free_top=False)
    A0 = s0c['A'][:, s0c['used']]
    ev0 = np.sort(spla.eigsh((A0.T @ A0).tocsc(), k=2, sigma=-1e-9, which='LM', return_eigenvectors=False))
    print("        cubic, no free surface: two smallest eigenvalues %.3g, %.3g (one zero: one free constant)" % tuple(ev0))
    check(ev[0] > 1.0 and ev0[0] < 1e-6, "Zn: interface pinning makes the normal matrix nonsingular; cubic: singular")
    # FE refinement study: sharp versus smooth eigenstrain
    print("     refinement study (20x20x14 voxels, 8 grains): FE subdivisions r per voxel")
    P2 = Poly(N=(20, 20, 14), nseed=8, seed=7)
    mask2 = np.zeros(P2.N, bool); mask2[3:17, 3:17, 0:11] = True
    inner2 = np.zeros_like(mask2); inner2[4:16, 4:16, 0:10] = True
    for smooth in (False, True):
        for r in (1, 2):
            Fr_ = P2.forward('cubic', r=r, smooth=smooth)
            s_, _ = _build(Fr_, mask2)
            th_, _ = solve_ls(s_)
            mm_ = inner2 & ~np.isnan(th_)
            print("        %s eigenstrain, r=%d: rms theta %.2e, rms err %.2e" % ("smooth" if smooth else "sharp ",
                  r, _rms(Fr_['theta'][mm_]), _rms((th_ - Fr_['theta'])[mm_])))
    print("     [%.0fs]" % (time.time() - t0))


def numerics_main():
    if not HAVE_NP:
        print("numpy/scipy not available")
        sys.exit(2)
    t = time.time()
    for f in (N1, N2, N3, N4):
        t1 = time.time()
        f()
        print("     [%.1f s]" % (time.time() - t1))
    print("total %.1f s; %d failure(s)" % (time.time() - t, len(FAILS)))
    sys.exit(1 if FAILS else 0)


if __name__ == "__main__":
    if "--numerics" in sys.argv:
        numerics_main()
    else:
        for f in (E1, E2, E3, E4, E5, E6):
            t = time.time()
            f()
            print(f"     [{time.time() - t:.1f} s]")
        print(f"total {time.time() - T0:.1f} s; {len(FAILS)} failure(s)")
        sys.exit(1 if FAILS else 0)
