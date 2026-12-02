#!/usr/bin/env python3
"""Exact per-frequency kernel dimensions for strain tomography about one or two rotation axes.

Run W4-E, 2026-11-29. Standard library only (fractions). Runtime: about a second.

Fourier slice: for a beam direction u, the 2-D Fourier transform of the ray data in the plane u-perp is the
3-D Fourier transform of the field restricted to that plane.  So at a spatial frequency k the eligible beams are
the directions u with u . a = 0 (one rotation axis a, beams perpendicular to it) and u . k = 0, and each eligible
beam contributes the data functional of the model applied to the symbol eps_hat(k) (a symmetric 3x3 matrix).

Models (data per beam u, as linear functionals of the symmetric strain eps):
  LRT    u^T eps u                                     (Bragg-edge transmission)
  TRT    x^T eps y for x, y in u-perp                  (full ring, high-energy limit, theta_B -> 0)
  MIX    kappa^T eps kappa for all kappa(eta) = cos(th) n(eta) - sin(th) u, eta on the ring (one reflection,
         Bragg angle th, n(eta) the unit transverse azimuth vector)
  MIXEVEN the same with opposite ring sectors averaged (eta and eta+pi)
Constraint EQ (isotropic elastic strain of a self-equilibrated, traction-free stress extended by zero):
  eps = alpha S + beta tr(S) I with S symmetric and S k = 0.
Exact ranks over Q; rational directions via Pythagorean parametrisation.
"""
from fractions import Fraction as F
import itertools, sys, time

T0 = time.time()

def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def dot(a, b):
    return sum(x*y for x, y in zip(a, b))
def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))
def scal(c, a):
    return tuple(c*x for x in a)

def rank(rows):
    M = [list(r) for r in rows if any(x != 0 for x in r)]
    if not M:
        return 0
    n = len(M[0]); r = 0
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]
                M[i] = [x - f*y for x, y in zip(M[i], M[r])]
        r += 1
        if r == len(M):
            break
    return r

# symmetric matrix <-> 6-vector; basis of Sym(3)
IDX = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]
def sym_basis():
    out = []
    for (i, j) in IDX:
        m = [[F(0)]*3 for _ in range(3)]
        m[i][j] = F(1); m[j][i] = F(1)
        out.append(m)
    return out
def outer(x, y):
    return [[F(x[i])*F(y[j]) for j in range(3)] for i in range(3)]
def symm(x, y):
    a = outer(x, y); b = outer(y, x)
    return [[a[i][j]+b[i][j] for j in range(3)] for i in range(3)]
def form(m, x, y):
    return sum(F(x[i])*m[i][j]*F(y[j]) for i in range(3) for j in range(3))
def trace(m):
    return m[0][0]+m[1][1]+m[2][2]

def rational_unit(t):
    """Rational point on the unit circle."""
    t = F(t)
    return ((1-t*t)/(1+t*t), 2*t/(1+t*t))

# ---- eligible beams for one axis a at frequency k -------------------------------------------------------
TS = [F(0), F(1, 2), F(1, 3), F(2), F(-3, 5), F(5, 7)]
def perp_basis(a):
    """Two vectors spanning a-perp (not normalised)."""
    for e in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]:
        c = cross(a, e)
        if any(c):
            return c, cross(a, c)
def eligible_beams(a, k):
    """Beams u with u.a = 0 and u.k = 0 (several if k is parallel to a)."""
    w = cross(a, k)
    if any(w):
        return [w]
    p, q = perp_basis(a)
    out = []
    for t in TS:
        c, s = rational_unit(t)
        out.append(tuple(c*x + s*y for x, y in zip(p, q)))
    return out

# ---- data functionals -----------------------------------------------------------------------------------
def functionals(model, u, th=None):
    """List of (x, y) pairs: functional eps -> x^T eps y (symmetrised implicitly)."""
    if model == 'LRT':
        return [(u, u)]
    p = cross(u, (1, 0, 0)) if any(cross(u, (1, 0, 0))) else cross(u, (0, 1, 0))
    q = cross(u, p)  # p, q span u-perp, orthogonal, |p|^2 |u|^2 = |q|^2
    if model == 'TRT':
        return [(p, p), (p, q), (q, q)]
    # MIX: kappa = cos(th) n - sin(th) u_hat; work with unnormalised but exact: scale u so |u| matches |p|
    # n = (cos eta p_hat + sin eta q_hat); to stay rational use p_hat = p/|p|, etc. Instead use quadratic
    # forms with exact rational norms: choose u, p, q so that the norms are rational squares (they are, below).
    raise ValueError

def unit_frame(u):
    """Rational orthonormal frame (uh, ph, qh) with uh parallel to u, when |u| is rational; else None."""
    nu2 = dot(u, u)
    return nu2

def isqrt_frac(x):
    x = F(x)
    import math
    n, d = x.numerator, x.denominator
    rn, rd = math.isqrt(n), math.isqrt(d)
    if rn*rn == n and rd*rd == d:
        return F(rn, rd)
    return None

def data_matrix(model, a_list, k, eq=None, th=None, alpha=None, beta=None):
    """Rows = data functionals pulled back to the parameter space (Sym(3), or S with Sk=0 under EQ)."""
    if eq:
        # parameter: S in Sym(k-perp); basis from two vectors spanning k-perp
        p, q = perp_basis(k)
        params = [outer(p, p), symm(p, q), outer(q, q)]
        def to_eps(S):
            tr = trace(S)
            return [[alpha*S[i][j] + (beta*tr if i == j else 0) for j in range(3)] for i in range(3)]
        params = [to_eps(S) for S in params]
    else:
        params = sym_basis()
    rows = []
    for a in a_list:
        for u in eligible_beams(a, k):
            if model in ('LRT', 'TRT'):
                for (x, y) in functionals(model, u):
                    rows.append([form(m, x, y) for m in params])
            else:
                # MIX / MIXEVEN with Bragg angle th given as rational point (c, s) on the unit circle;
                # need a rational orthonormal frame of u-perp: rows only need to span the same space, so use
                # kappa = c n |u| - s u |n| with n in u-perp (n unnormalised, |n| rational chosen).
                c, s = th
                p = cross(u, (1, 0, 0)) if any(cross(u, (1, 0, 0))) else cross(u, (0, 1, 0))
                q = cross(u, p)
                nu = isqrt_frac(dot(u, u)); npp = isqrt_frac(dot(p, p)); nq = isqrt_frac(dot(q, q))
                assert nu is not None and npp is not None and nq is not None, (u, p, q)
                ph = scal(1/npp, p); qh = scal(1/nq, q); uh = scal(1/nu, u)
                kap = []
                for t in TS + [F(7), F(-1, 4)]:
                    ce, se = rational_unit(t)
                    n = tuple(ce*x + se*y for x, y in zip(ph, qh))
                    k1 = tuple(c*x - s*y for x, y in zip(n, uh))
                    if model == 'MIX':
                        kap.append([form(m, k1, k1) for m in params])
                    else:  # average of eta and eta + pi
                        k2 = tuple(-c*x - s*y for x, y in zip(n, uh))
                        kap.append([(form(m, k1, k1) + form(m, k2, k2)) / 2 for m in params])
                rows.extend(kap)
    return rows, len(params)

def kernel_dim(*args, **kw):
    rows, n = data_matrix(*args, **kw)
    return n - rank(rows)

# ---- tests ----------------------------------------------------------------------------------------------
a = (0, 0, 1)
b = (1, 0, 0)
ALPHA, BETA = F(13, 10), F(-3, 10)      # isotropic compliance, E = 1, nu = 3/10
FAILS = []
def check(name, got, want):
    ok = got == want
    print(f"{'ok  ' if ok else 'FAIL'} {name}: {got} (expected {want})")
    if not ok:
        FAILS.append(name)

gen_ks = [(1, 2, 3), (F(2, 3), F(-5, 7), F(1, 2)), (3, -1, 4), (1, 1, 5), (-2, 7, -1)]
print("== one axis a = e3, k not parallel to a (generic k) ==")
for k in gen_ks:
    check(f"LRT        k={k}", kernel_dim('LRT', [a], k), 5)
    check(f"TRT        k={k}", kernel_dim('TRT', [a], k), 3)
    check(f"LRT+EQ     k={k}", kernel_dim('LRT', [a], k, eq=True, alpha=ALPHA, beta=BETA), 2)
    check(f"TRT+EQ     k={k}", kernel_dim('TRT', [a], k, eq=True, alpha=ALPHA, beta=BETA), 1)
    check(f"TRT+EQ b=0 k={k}", kernel_dim('TRT', [a], k, eq=True, alpha=ALPHA, beta=F(0)), 2)
print("== one axis, k parallel to a ==")
for k in [(0, 0, 1), (0, 0, F(-7, 3))]:
    check(f"LRT    k={k}", kernel_dim('LRT', [a], k), 3)
    check(f"TRT    k={k}", kernel_dim('TRT', [a], k), 0)
    check(f"LRT+EQ k={k}", kernel_dim('LRT', [a], k, eq=True, alpha=ALPHA, beta=BETA), 0)
    check(f"TRT+EQ k={k}", kernel_dim('TRT', [a], k, eq=True, alpha=ALPHA, beta=BETA), 0)

print("== the explicit one-axis TRT+EQ kernel symbol S = w v^T + v w^T, w = a x k, v = k x w ==")
for k in gen_ks + [(1, 0, 0), (0, 1, 1), (2, -3, 0)]:
    w = cross(a, k); v = cross(k, w)
    S = symm(w, v)
    Sk = [sum(S[i][j]*F(k[j]) for j in range(3)) for i in range(3)]
    eps = [[ALPHA*S[i][j] + (BETA*trace(S) if i == j else 0) for j in range(3)] for i in range(3)]
    dat = [form(eps, x, y) for (x, y) in functionals('TRT', w)]
    nonzero = any(x != 0 for row in S for x in row)
    check(f"S(k)k=0, trS=0, TRT data 0, S!=0 at k={k}",
          (all(x == 0 for x in Sk), trace(S) == 0, all(x == 0 for x in dat), nonzero), (True, True, True, True))

print("== finite Bragg angle, one reflection, full ring (one axis) ==")
# need rational |u|, |p|, |q| for the exact frame: choose k so that w = a x k has rational norm etc.
# k = (3, 4, 12): w = (-4, 3, 0), |w| = 5; p = w x e1 = (0, 0, -3), q = w x p = (-9, -12, 0): norms 3 and 15.
th = rational_unit(F(1, 20))  # theta_B with tan(theta/2) = 1/20, about 5.7 degrees
for k in [(3, 4, 12), (3, 4, 0), (6, 8, 5)]:
    check(f"MIX        k={k}", kernel_dim('MIX', [a], k, th=th), 1)
    check(f"MIXEVEN    k={k}", kernel_dim('MIXEVEN', [a], k, th=th), 3)
    check(f"MIX+EQ     k={k}", kernel_dim('MIX', [a], k, eq=True, th=th, alpha=ALPHA, beta=BETA), 0)
    check(f"MIXEVEN+EQ k={k}", kernel_dim('MIXEVEN', [a], k, eq=True, th=th, alpha=ALPHA, beta=BETA), 1)
    check(f"MIX(th=0)+EQ k={k} (=TRT)", kernel_dim('MIX', [a], k, eq=True, th=(F(1), F(0)), alpha=ALPHA, beta=BETA), 1)
# exceptional Bragg angle for MIX+EQ: beta + alpha sin^2 th = 0, i.e. sin^2 th = nu/(1+nu); with nu = 9/16
# (unphysical > 1/2 but exact): sin^2 = 9/25, sin = 3/5, cos = 4/5; alpha = 25/16, beta = -9/16
check("MIX+EQ at sin^2 th = nu/(1+nu) (nu=9/16), k=(3,4,12)",
      kernel_dim('MIX', [a], (3, 4, 12), eq=True, th=(F(4, 5), F(3, 5)), alpha=F(25, 16), beta=F(-9, 16)), 1)

print("== two reflections (Bragg angles th1 != th2), one axis, no EQ: injective ==")
th2 = rational_unit(F(1, 9))
for k in [(3, 4, 12), (3, 4, 0), (6, 8, 5)]:
    r1, n = data_matrix('MIX', [a], k, th=th); r2, _ = data_matrix('MIX', [a], k, th=th2)
    check(f"MIX two reflections k={k}", n - rank(r1 + r2), 0)
    r1, n = data_matrix('MIXEVEN', [a], k, th=th); r2, _ = data_matrix('MIXEVEN', [a], k, th=th2)
    check(f"MIXEVEN two reflections k={k} (shear-type kernel remains)", n - rank(r1 + r2), 2)
print("== two orthogonal axes a = e3, b = e1, TRT+EQ ==")
for k in gen_ks:
    check(f"generic k={k}", kernel_dim('TRT', [a, b], k, eq=True, alpha=ALPHA, beta=BETA), 0)
for k in [(1, 2, 0), (0, 2, 3), (1, 0, 3), (F(1, 2), F(-5, 3), 0)]:
    check(f"coordinate-plane k={k}", kernel_dim('TRT', [a, b], k, eq=True, alpha=ALPHA, beta=BETA), 1)
print("== two orthogonal axes, TRT+EQ with beta = 0 (nu = 0): no trace channel ==")
for k in gen_ks:
    check(f"TRT+EQ b=0 two axes k={k}", kernel_dim('TRT', [a, b], k, eq=True, alpha=ALPHA, beta=F(0)), 1)
print("== two orthogonal axes, LRT+EQ (one datum per axis per frequency) ==")
for k in gen_ks:
    check(f"LRT+EQ two axes k={k}", kernel_dim('LRT', [a, b], k, eq=True, alpha=ALPHA, beta=BETA), 1)
c3 = (0, 1, 0)
print("== three orthogonal axes, LRT+EQ ==")
for k in gen_ks:
    check(f"LRT+EQ three axes k={k}", kernel_dim('LRT', [a, b, c3], k, eq=True, alpha=ALPHA, beta=BETA), 0)
print("== two non-orthogonal axes a = e3, b = (1,0,1): degeneracy plane k.(a x b)=0 and cone a.b=(a.k)(b.k)/|k|^2 ==")
b2 = (1, 0, 1)
for k in gen_ks:
    check(f"generic k={k}", kernel_dim('TRT', [a, b2], k, eq=True, alpha=ALPHA, beta=BETA), 0)
# plane: a x b2 = (0,1,0) -> k2 = 0 ; cone: |k|^2 = k3 (k1 + k3)  e.g. k = (1, 1, 1): 3 = 1*2? no.
# k = (0, 1, 1): |k|^2 = 2, k3 (k1 + k3) = 1 -> no.  k = (1, 0, 2) on plane. cone example: k3 (k1+k3) = |k|^2
# <=> k1 k3 = k1^2 + k2^2 ; k = (1, 2, 5): 5 = 1 + 4 yes.
for k in [(1, 0, 2), (3, 0, -1), (1, 2, 5), (2, 4, 10), (1, -2, 5)]:
    check(f"degenerate k={k}", kernel_dim('TRT', [a, b2], k, eq=True, alpha=ALPHA, beta=BETA), 1)

print("== two orthogonal axes: sin^2(2 theta) = 4 k1^2 k2^2 k3^2 |k|^2 / ((k1^2+k2^2)(k2^2+k3^2))^2 ==")
# theta = angle in k-perp between v = k x (a x k) and v_b = k x (b x k); on the unit kernel direction the
# second-axis datum is alpha sin(2 theta)/sqrt2 (normalised functionals), an upper bound for sigma_min.
for k in [tuple(map(F, kk)) for kk in gen_ks + [(1, 2, 0), (F(3, 4), 5, -2)]]:
    w = cross(a, k); v = cross(k, w); vb = cross(k, cross(b, k))
    cos2 = dot(v, vb)**2 / (dot(v, v)*dot(vb, vb)); sin2 = dot(w, vb)**2 / (dot(w, w)*dot(vb, vb))
    lhs = 4*sin2*cos2
    k1, k2, k3 = map(F, k); K = k1*k1 + k2*k2 + k3*k3
    rhs = 4*k1**2*k2**2*k3**2*K / ((k1*k1 + k2*k2)*(k2*k2 + k3*k3))**2
    check(f"sin^2(2theta) formula k={k}", (lhs == rhs, cos2 + sin2 == 1), (True, True))

print(f"\n{len(FAILS)} failures; runtime {time.time()-T0:.2f} s")
sys.exit(1 if FAILS else 0)
