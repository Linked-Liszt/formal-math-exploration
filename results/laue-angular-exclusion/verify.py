"""Angular exclusion for cubic Laue indexing: standalone checks (claude-opus-5-5, 2026-11-29).

Run from the repository root, one section at a time if you like:

  lean/capped.sh -m 8G uv run --offline --with numpy --with scipy python \
      results/laue-angular-exclusion/verify.py SECTION [SECTION ...]

Sections
  exact      exact integer/rational checks: list sizes, separation angles, twin and Sigma-5 scores,
             distances of the witnesses from O and from the twins, the 9-line pose and its cap
             (seconds)
  caps       the 60 cap counts C_M(phi*(eps,delta)): exact rational witness + sphere covering
             (about 10 to 20 minutes; the P, M = 50 cells dominate)
  far        the 16 spherical far-region coverings at eps = 1e-3 (about 1 minute)
  detB       detector, twins included, four lattices at eps = 1e-3 (about 2 minutes)
  detU       detector, twins excluded (long: Si dominates, up to an hour)
  witness    exact physical witnesses on the detector (twin and Sigma-5 poses) (seconds)
  visible    distribution of the number of visible lines over random true orientations (sampled)
  all        everything above

Soundness. Upper bounds (cap coverings, far coverings, detector coverings) are evaluated in IEEE
double precision with an additive safety margin of 1e-9 on every chord/cosine threshold; all
quantities are dot products of vectors with entries of size <= 1, whose rounding error is below
1e-14, so each test can only over-count. This is not interval arithmetic. Lower bounds (witnesses)
are checked in exact rational arithmetic. Memory: under 1 GB.
"""
import math, sys, time, json
from fractions import Fraction as Fr
from math import gcd, isqrt
from itertools import product
import numpy as np
from scipy.spatial import cKDTree

SQ3 = math.sqrt(3)

# ---------------------------------------------------------------- lists

def height(h, kind):
    x, y, z = h
    ok = kind == 'P' or (kind == 'F' and x % 2 == y % 2 == z % 2) or (kind == 'I' and (x + y + z) % 2 == 0)
    return (x * x + y * y + z * z) * (1 if ok else 4)

def lines(M, kind):
    r = isqrt(M)
    return [h for h in product(range(-r, r + 1), repeat=3)
            if h > (0, 0, 0) and gcd(*h) == 1 and height(h, kind) <= M]

def unit(A):
    a = np.array(A, float)
    return a / np.linalg.norm(a, axis=1)[:, None]

def min_sine_sq(A, B):
    """exact minimum of sin^2 of the angle between a line of A and a different line of B"""
    best = None
    for p in A:
        pp = sum(x * x for x in p)
        for q in B:
            c = (p[1] * q[2] - p[2] * q[1], p[2] * q[0] - p[0] * q[2], p[0] * q[1] - p[1] * q[0])
            c2 = sum(x * x for x in c)
            if c2:
                v = Fr(c2, pp * sum(x * x for x in q))
                if best is None or v < best:
                    best = v
    return best

def sigma_float(A, B):
    a = np.array(A, dtype=np.int64); b = np.array(B, dtype=np.int64)
    best = 9.0
    for s in range(0, len(a), 200):
        cr = np.cross(a[s:s + 200, None, :], b[None, :, :]); c2 = (cr ** 2).sum(-1)
        n = (a[s:s + 200] ** 2).sum(1)[:, None] * (b ** 2).sum(1)[None, :]
        v = np.where(c2 > 0, c2 / n, 9.0).min()
        best = min(best, v)
    return math.asin(math.sqrt(best))

TWIN3 = ((-1, 2, 2), (2, -1, 2), (2, 2, -1))   # 3 x (half turn about [111]); same match set as (3,1,1,1)

def twin_gap(A, B):
    Bs = set(B); hits = 0; km = []
    for p in A:
        k = [sum(TWIN3[i][j] * p[j] for j in range(3)) for i in range(3)]
        g = gcd(*k); k = tuple(x // g for x in k)
        if k < (0, 0, 0): k = tuple(-x for x in k)
        if k in Bs: hits += 1
        else: km.append(k)
    if not km:
        return hits, math.pi / 2
    return hits, sigma_float(km, B)

# ---------------------------------------------------------------- rotations

def qmat(q):
    a, b, c, d = q[..., 0], q[..., 1], q[..., 2], q[..., 3]
    R = np.empty(q.shape[:-1] + (3, 3))
    R[..., 0, 0] = a*a+b*b-c*c-d*d; R[..., 0, 1] = 2*(b*c-a*d); R[..., 0, 2] = 2*(b*d+a*c)
    R[..., 1, 0] = 2*(b*c+a*d); R[..., 1, 1] = a*a-b*b+c*c-d*d; R[..., 1, 2] = 2*(c*d-a*b)
    R[..., 2, 0] = 2*(b*d-a*c); R[..., 2, 1] = 2*(c*d+a*b); R[..., 2, 2] = a*a-b*b-c*c+d*d
    return R

def qmat_int(q):
    a, b, c, d = q
    rows = ((a*a+b*b-c*c-d*d, 2*(b*c-a*d), 2*(b*d+a*c)), (2*(b*c+a*d), a*a-b*b+c*c-d*d, 2*(c*d-a*b)),
            (2*(b*d-a*c), 2*(c*d+a*b), a*a-b*b-c*c+d*d))
    return rows, a*a+b*b+c*c+d*d

def qmul(p, q):
    a1, b1, c1, d1 = p; a2, b2, c2, d2 = q
    return np.array([a1*a2-b1*b2-c1*c2-d1*d2, a1*b2+b1*a2+c1*d2-d1*c2,
                     a1*c2-b1*d2+c1*a2+d1*b2, a1*d2+b1*c2-c1*b2+d1*a2])

def cubic_quats():
    S = set()
    for q in product((-1, 0, 1), repeat=4):
        n = sum(x * x for x in q)
        if n in (1, 2, 4): S.add(tuple(x / math.sqrt(n) for x in q))
    for q in product((-1, 1), repeat=4): S.add(tuple(x / 2 for x in q))
    return np.array(sorted(S))

OQ = cubic_quats(); assert len(OQ) == 48
TW = np.array([3, 1, 1, 1]) / math.sqrt(12)

def twin_quats():
    S = {}
    for g in OQ:
        for h in OQ:
            t = qmul(qmul(g, TW), h); S[tuple(np.round(t, 12))] = t
    return np.array(list(S.values()))

TQ = twin_quats(); assert len(TQ) == 192

def cubic_mats():
    Ms = {}
    for q in OQ:
        R = np.round(qmat(q[None])[0]).astype(int); Ms[R.tobytes()] = R
    return np.array(list(Ms.values()), float)

OM = cubic_mats(); assert len(OM) == 24

def in_domain(cen, h):
    """box [c-h, c+h] meets the double-coset domain 0 <= p2 <= p1 <= 5/12, |p3| <= p2"""
    a = cen - h; b = cen + h
    m3 = np.where((a[:, 2] <= 0) & (b[:, 2] >= 0), 0.0, np.minimum(np.abs(a[:, 2]), np.abs(b[:, 2])))
    p2 = np.minimum(b[:, 1], b[:, 0])
    return (p2 >= a[:, 1]) & (p2 >= m3) & (b[:, 0] >= 0) & (b[:, 1] >= 0)

OFFS = np.array(list(product((-5, 5), repeat=3)), dtype=np.int64)

def rot_dist_deg(q, Qset):
    q = np.asarray(q, float); q = q / np.linalg.norm(q)
    return 2 * math.degrees(math.acos(min(1.0, float(np.abs(Qset @ q).max()))))

# ---------------------------------------------------------------- exact witnesses

def exact_score(q, kind, M, Mp):
    R, _ = qmat_int(q); n = 0
    for h in lines(M, kind):
        k = [sum(R[i][j] * h[j] for j in range(3)) for i in range(3)]
        g = gcd(*k); k = tuple(x // g for x in k)
        if height(k, kind) <= Mp: n += 1
    return n

PI_LO = Fr(314159265358979, 10**14); PI_HI = Fr(314159265358980, 10**14)
def sin_lo(x): return x - x**3 / 6
def sin_hi(x): return x - x**3 / 6 + x**5 / 120

def s2_bounds(eps, deg):
    """rational bounds on (sin(eps/2)/sin(delta/2))^2; eps in rad, delta in degrees"""
    e = Fr(eps) / 2; dlo = Fr(deg) * PI_LO / 360; dhi = Fr(deg) * PI_HI / 360
    return (sin_lo(e) / sin_hi(dhi)) ** 2, (sin_hi(e) / sin_lo(dlo)) ** 2

def exact_cap_witness(A, n, s2lo):
    """#{p in A : sin^2 angle(p, n) <= s2lo}, exactly; these lines are matched by the rotation by
    exactly delta about n (they move by chord 2 sin(delta/2) sin angle <= 2 sin(eps/2))."""
    nn = sum(x * x for x in n); c = 0
    for p in A:
        pp = sum(x * x for x in p); d = sum(a * b for a, b in zip(p, n))
        if Fr(d * d, pp * nn) >= 1 - s2lo: c += 1
    return c

# ---------------------------------------------------------------- cap counts

def capmax(A, phi, margin=1e-9):
    """max over arrangement vertices and centres of #{p : angle(p, n) <= phi} (inclusive margin)"""
    U = unit(A); c = math.cos(phi)
    G = np.abs(U @ U.T); cnt = (G >= c - margin).sum(1)
    best = int(cnt.max()); arg = U[cnt.argmax()]
    n = len(U)
    for i in range(n):
        for sgn in (1, -1):
            V = sgn * U[i + 1:]; ui = U[i]; d = V @ ui
            a = c / (1 + d); rest = 1 - a * a * (2 + 2 * d)
            ok = (rest >= -1e-12) & (d < 1 - 1e-12) & (d > -1 + 1e-12)
            if not ok.any(): continue
            Vk = V[ok]; ak = a[ok]; dk = d[ok]; restk = np.maximum(rest[ok], 0)
            cr = np.cross(ui, Vk); b = np.sqrt(restk / (1 - dk * dk))
            for s in (1, -1):
                N = ak[:, None] * (ui + Vk) + s * b[:, None] * cr
                N /= np.linalg.norm(N, axis=1)[:, None]
                cnts = (np.abs(N @ U.T) >= c - margin).sum(1)
                k = cnts.argmax()
                if cnts[k] > best: best = int(cnts[k]); arg = N[k]
    return best, arg

def sphere_cover(A, phi, tau, maxlev=30, maxboxes=20_000_000):
    """certify no axis has more than tau lines within phi: cube-map squares on 3 faces"""
    U = unit(A); F = np.arange(3); UV = np.zeros((3, 2)); h = 1.0; boxes = 0
    for lev in range(maxlev + 1):
        r = 2 * math.asin(min(1.0, math.sqrt(2) * h / 2))
        c = math.cos(min(math.pi / 2, phi + r)) - 1e-9
        bad = []
        for s0 in range(0, len(F), 20000):
            f = F[s0:s0 + 20000]; uv = UV[s0:s0 + 20000]
            N = np.zeros((len(f), 3)); idx = np.arange(len(f))
            N[idx, f] = 1; N[idx, (f + 1) % 3] = uv[:, 0]; N[idx, (f + 2) % 3] = uv[:, 1]
            N /= np.linalg.norm(N, axis=1)[:, None]
            cnt = (np.abs(N @ U.T) >= c).sum(1)
            bad.append(np.nonzero(cnt > tau)[0] + s0)
        bad = np.concatenate(bad); boxes += len(F)
        if len(bad) == 0: return True, boxes
        if lev >= maxlev or boxes > maxboxes: return False, boxes
        F = np.repeat(F[bad], 4); d = np.array([[-1, -1], [-1, 1], [1, -1], [1, 1]]) * (h / 2)
        UV = (UV[bad][:, None, :] + d[None]).reshape(-1, 2); h /= 2
    return False, boxes

def certify_cap(A, eps, deg):
    s2lo, s2hi = s2_bounds(eps, deg)
    if s2lo >= 1:
        return dict(value=len(A), note='delta <= eps: every line moves by at most eps')
    s = math.sin(float(eps) / 2) / math.sin(math.radians(float(deg)) / 2)
    phi = math.asin(min(1, s))
    best, arg = capmax(A, phi)
    U = unit(A); c = math.cos(phi)
    inside = np.abs(U @ arg) >= c - 1e-9
    Ui = U[inside] * np.sign(U[inside] @ arg)[:, None]
    order = np.argsort(Ui @ arg)
    lo, wit = 0, None
    for cen in (Ui[order[:2]].sum(0), Ui.sum(0)):
        cen = cen / np.linalg.norm(cen)
        for t in (0, 1e-8, 1e-7, 1e-6, 1e-5, 1e-4, 1e-3, 3e-3, 1e-2):
            n = arg + t * cen; n /= np.linalg.norm(n)
            ni = tuple(int(round(x * 10**7)) for x in n)
            k = exact_cap_witness(A, ni, s2lo)
            if k > lo: lo, wit = k, ni
            if lo == best: break
        if lo == best: break
    phi_hi = math.asin(min(1.0, math.sqrt(float(s2hi)))) + 1e-12
    tau = max(lo, best)
    ok, boxes = sphere_cover(A, phi_hi, tau)
    return dict(value=lo if (ok and lo == tau) else None, lower=lo, upper=tau if ok else None,
                witness_axis=wit, phi_deg=round(math.degrees(phi), 4), cover_boxes=boxes)

# ---------------------------------------------------------------- spherical far region

def far_cover(kind, M, Mp, eps, tau, etaO, etaT=None, maxlev=13, chunk=1500):
    A = lines(M, kind); B = lines(Mp, kind)
    P = unit(A); Qt = unit(B); tree = cKDTree(np.vstack([Qt, -Qt]))
    ce = 2 * math.sin(eps / 2); marg = 1e-9
    den = 12; cen = np.array([[0, 0, 0]], dtype=np.int64); tot = 0
    tanO = math.tan(etaO / 2)
    for lev in range(maxlev + 1):
        h = 5.0 / den; c = cen / den
        keep = in_domain(c, h); cen = cen[keep]; c = c[keep]; nb = len(cen)
        if nb == 0: break
        q = np.hstack([np.ones((nb, 1)), c]); q /= np.linalg.norm(q, axis=1)[:, None]
        rad = SQ3 * h
        live = ~(np.linalg.norm(c, axis=1) + rad < tanO)
        if etaT is not None:
            ip = np.minimum(np.abs(q @ TQ.T).max(1), 1.0)
            live &= ~(np.arccos(ip) + 2 * np.arcsin(min(rad / 2, 1.0)) < etaT / 2)
        fail = []
        for s in range(0, nb, chunk):
            idx = np.nonzero(live[s:s + chunk])[0] + s
            if len(idx) == 0: continue
            R = qmat(q[idx]); thr = ce + 2 * rad + marg
            X = np.einsum('nij,pj->npi', R, P).reshape(-1, 3)
            d, _ = tree.query(X, k=1, distance_upper_bound=thr + 1e-12)
            ub = (d.reshape(len(idx), -1) <= thr).sum(1)
            fail.extend(idx[ub > tau].tolist())
        tot += int(live.sum())
        if not fail: return True, tot
        if lev == maxlev: return False, tot
        F = cen[fail]; cen = (2 * F[:, None, :] + OFFS[None]).reshape(-1, 3); den *= 2
    return True, tot

SPHERE = {('P', 20, 20): (55, 29), ('P', 20, 40): (58, 31), ('P', 50, 50): (205, 129), ('P', 50, 100): (241, 133),
          ('F', 20, 20): (16, 11), ('F', 20, 40): (22, 11), ('F', 50, 50): (43, 25), ('F', 50, 100): (52, 31)}

# ---------------------------------------------------------------- detector

SIDE, DIST, EMIN, EMAX, CK = 410.0, 510.0, 7.0, 30.0, 12.398
WID = SIDE / 2; LNORM = math.hypot(DIST, WID)
COSMIN = 0.7987861629758636   # outward-rounded lower bound for |v.v'| over aperture normals (two-cutoff run)
LATT = (3.52, 3.61, 4.05, 5.43)

def menv(a):
    sin_hi = 0.372958517052   # outward-rounded sin(atan(205/510)), as in the two-cutoff run
    return int((2 * a * EMAX / CK) ** 2 * (1 + sin_hi) / 2)

def ray(v):
    return np.stack([1 - 2 * v[..., 0] ** 2, -2 * v[..., 0] * v[..., 1], -2 * v[..., 0] * v[..., 2]], -1)

def pass_mask(V, rho, edge, marg=1e-9):
    """necessary condition that some observed ray lies within chord rho of the centre ray t(V)"""
    t = ray(V)
    ok = (-t[..., 2] <= rho + marg)
    g = DIST * np.maximum(np.abs(t[..., 0]), np.abs(t[..., 1])) - WID * t[..., 2]
    ok &= (g <= LNORM * rho + marg)
    ok &= (t[..., 0] <= edge[None, :] + rho + marg)
    return ok

def edge_of(h, a):
    return 1 - CK ** 2 * np.asarray(h, float) / (2 * a * a * EMAX ** 2)

def fit_cover(X, hmin, tau, ctol, a, maxlev=11, symmetric=False, chunk=400, maxboxes=3_000_000):
    """certify max_G #{p in X : G p within chord ctol of the energy-aware aperture} <= tau"""
    X = np.asarray(X, float)
    if len(X) <= tau: return True, 0
    Y = X[None] if symmetric else np.einsum('gij,pj->gpi', OM, X)
    ng, nx, _ = Y.shape; Yf = Y.reshape(-1, 3); e = np.tile(edge_of(hmin, a), ng)
    den = 12; cen = np.zeros((1, 3), np.int64); boxes = 0
    for lev in range(maxlev + 1):
        h = 5.0 / den; rho = 2 * (ctol + 2 * SQ3 * h); fail = []
        for s in range(0, len(cen), chunk):
            c = cen[s:s + chunk] / den
            q = np.hstack([np.ones((len(c), 1)), c]); q /= np.linalg.norm(q, axis=1)[:, None]
            V = np.einsum('nij,yj->nyi', qmat(q), Yf)
            cnt = pass_mask(V, np.full((len(c), 1), rho), e).reshape(len(c), ng, nx).sum(2).max(1)
            fail.extend((np.nonzero(cnt > tau)[0] + s).tolist())
        boxes += len(cen)
        if not fail: return True, boxes
        if lev == maxlev or boxes > maxboxes: return False, boxes
        F = cen[fail]; cen = (2 * F[:, None, :] + OFFS[None]).reshape(-1, 3); den *= 2
    return False, boxes

def clique_cap(U, cosmin, tau):
    n = len(U)
    if n <= tau: return n
    G = np.abs(U @ U.T) >= cosmin
    nb = [0] * n
    for i in range(n):
        m = 0
        for j in np.nonzero(G[i])[0]:
            if j != i: m |= 1 << int(j)
        nb[i] = m
    best = 0
    def ext(mask, size):
        nonlocal best
        if size > best: best = size
        while mask and size + mask.bit_count() > best:
            if best > tau: return
            low = mask & -mask; mask -= low; i = low.bit_length() - 1
            ext(mask & nb[i], size + 1)
    ext((1 << n) - 1, 0)
    return best

class Det:
    def __init__(s, a, M=50):
        s.a = a; s.A = lines(M, 'F'); s.P = unit(s.A)
        s.Me = menv(a); s.B = lines(s.Me, 'F')
        s.H = np.array([height(k, 'F') for k in s.B] * 2)
        Q = unit(s.B); s.tree = cKDTree(np.vstack([Q, -Q])); s.hmin = s.H.min()
        s.sigma = sigma_float(s.A, s.B)
        s.ok = []; s.d = {}
    def Xset(s, R, rad, K=8):
        X = (R @ s.P.T).T
        d, i = s.tree.query(X, k=K, distance_upper_bound=rad)
        within = d <= rad; has = within[:, 0]
        Hh = np.where(within, s.H[np.minimum(i, len(s.H) - 1)], 10**9)
        hm = np.where(within[:, -1], s.hmin, Hh.min(1))   # if all K neighbours are inside, no height info
        return np.nonzero(has)[0], hm[has]
    def cached(s, idx, hm):
        key = (tuple(idx.tolist()), tuple(hm.tolist()))
        if key in s.d: return s.d[key]
        S = dict(zip(idx.tolist(), hm.tolist()))
        for X in s.ok:
            if all(p in X and X[p] <= h for p, h in S.items()): return True
        return None
    def store(s, idx, hm, ok):
        s.d[(tuple(idx.tolist()), tuple(hm.tolist()))] = ok
        if ok: s.ok.append(dict(zip(idx.tolist(), hm.tolist())))

def det_cover(det, eps, tau, etaO, etaT=None, maxlev=13, fitden=6144, fitmax=140, chunk=2000, fitboxes=60_000):
    c = 2 * math.sin(eps / 2); marg = 1e-9
    den = 12; cen = np.zeros((1, 3), np.int64); tanO = math.tan(etaO / 2); nbox = 0
    for lev in range(maxlev + 1):
        h = 5.0 / den; cc = cen / den
        keep = in_domain(cc, h); cen = cen[keep]; cc = cc[keep]
        if len(cen) == 0: break
        q = np.hstack([np.ones((len(cc), 1)), cc]); q /= np.linalg.norm(q, axis=1)[:, None]
        rad = SQ3 * h; thr = c + 2 * rad + marg
        live = ~(np.linalg.norm(cc, axis=1) + rad < tanO)
        if etaT is not None:
            ip = np.minimum(np.abs(q @ TQ.T).max(1), 1.0)
            live &= ~(np.arccos(ip) + 2 * np.arcsin(min(rad / 2, 1.0)) < etaT / 2)
        L = np.nonzero(live)[0]; fail = []
        for s0 in range(0, len(L), chunk):
            I = L[s0:s0 + chunk]; R = qmat(q[I])
            X = np.einsum('nij,pj->npi', R, det.P).reshape(-1, 3)
            d, _ = det.tree.query(X, k=1, distance_upper_bound=thr)
            cnt = (d.reshape(len(I), -1) <= thr).sum(1)
            for j in np.nonzero(cnt > tau)[0]:
                idx, hm = det.Xset(R[j], thr)
                if clique_cap(det.P[idx], COSMIN - 2 * c - 1e-9, tau) <= tau: continue
                if (den >= fitden or lev == maxlev) and len(idx) <= fitmax:
                    ok = det.cached(idx, hm)
                    if ok is None:
                        ok, _ = fit_cover(det.P[idx], hm, tau, c, det.a, maxboxes=fitboxes)
                        det.store(idx, hm, ok)
                    if ok: continue
                fail.append(I[j])
        nbox += len(L)
        if not fail: return True, nbox
        if lev == maxlev: return False, nbox
        F = cen[fail]; cen = (2 * F[:, None, :] + OFFS[None]).reshape(-1, 3); den *= 2
    return True, nbox

# exact physical model (rational) for witnesses
SIDEq, DISTq, EMINq, EMAXq, CKq = Fr(410), Fr(510), Fr(7), Fr(30), Fr(12398, 1000)

def dot(u, v): return sum(x * y for x, y in zip(u, v))

def visible_exact(G, h, Htrue, a):
    """ray of the lab normal G h (G = (integer rows, scale)) hits the square, and the true line of
    height Htrue has an allowed harmonic in [EMIN, EMAX]; exact rational arithmetic"""
    rows, s = G
    x, y, z = (dot(r, h) for r in rows)
    d = s * s * dot(h, h)
    X, Y, Z = d - 2 * x * x, -2 * x * y, -2 * x * z
    if Z <= 0 or 2 * DISTq * max(abs(X), abs(Y)) > SIDEq * Z or x == 0: return False
    first = CKq ** 2 * Htrue * d / (2 * a * x) ** 2          # E_first^2
    j = 0
    while (j + 1) ** 2 * first <= EMAXq ** 2: j += 1
    return j > 0 and j * j * first >= EMINq ** 2

def rel_matches(q, a, M=50):
    R, _ = qmat_int(q); Me = menv(float(a)); out = []
    for p in lines(M, 'F'):
        k = [sum(R[i][j] * p[j] for j in range(3)) for i in range(3)]
        g = gcd(*k); k = tuple(x // g for x in k); hk = height(k, 'F')
        if hk <= Me: out.append((p, hk))
    return out

def pose_count(pose, g, rel, a):
    Gc, s = qmat_int(pose)
    rows = tuple(tuple(sum(Gc[i][k] * g[k][j] for k in range(3)) for j in range(3)) for i in range(3))
    return sum(visible_exact((rows, s), p, hk, Fr(a)) for p, hk in rel_matches(rel, a))

# (relative quaternion, candidate pose (den,x,y,z), cubic matrix g applied on the right)
WITNESS = {
    # twins: poses of the two-cutoff run (candidate-to-lab quaternion, relative half turn)
    'twin': {3.52: ((0, 1, 1, 1), (21, 1, -20, 23), None), 3.61: ((0, 1, 1, 1), (19, 0, -22, 2), None),
             4.05: ((0, 1, -1, -1), (24576, 3855, -5935, 8005), None), 5.43: ((0, 1, 1, 1), (5, 20, -14, 21), None)},
    # Sigma-5 non-twin witnesses found here
    'sigma5': {3.52: ((2, 1, 0, 0), (192, -35, -15, -25), ((0, 0, -1), (0, 1, 0), (1, 0, 0))),
               3.61: ((2, 1, 0, 0), (192, -35, -15, -25), ((0, 0, -1), (0, 1, 0), (1, 0, 0))),
               4.05: ((2, 1, 0, 0), (192, -35, -15, -25), ((0, 0, -1), (0, 1, 0), (1, 0, 0))),
               5.43: ((2, 1, 0, 0), (192, -55, -65, -15), ((0, 0, 1), (0, 1, 0), (-1, 0, 0)))},
}

POSE9 = (24576, 7235, 4685, -8625)

# ---------------------------------------------------------------- sections

def sec_exact():
    print('== exact checks')
    for (k, M, Mp), (T, U) in SPHERE.items():
        A = lines(M, k); B = lines(Mp, k)
        t = exact_score((3, 1, 1, 1), k, M, Mp); s5 = exact_score((2, 1, 0, 0), k, M, Mp)
        assert (t, s5) == (T, U), (k, M, Mp, t, s5)
        s2 = min_sine_sq(A, B)
        print(f'{k}({M},{Mp}): |D_M|={len(A)} |D_M\'|={len(B)} twin={t} sigma5={s5} '
              f'sin^2(sigma)={s2} sigma={math.degrees(math.asin(math.sqrt(float(s2)))):.4f} deg')
    print('distance of Sigma5 (2,1,0,0) from O: %.3f deg, from the twins: %.3f deg'
          % (rot_dist_deg((2, 1, 0, 0), OQ), rot_dist_deg((2, 1, 0, 0), TQ)))
    print('distance of the twin (3,1,1,1) from O: %.3f deg' % rot_dist_deg((3, 1, 1, 1), OQ))
    G = qmat_int(POSE9); A = lines(50, 'F')
    for a in LATT:
        V = [h for h in A if visible_exact(G, h, height(h, 'F'), Fr(a))]
        assert len(V) == 9
    V = [h for h in A if visible_exact(G, h, height(h, 'F'), Fr(3.52))]
    axis = (8545088, 2370297, -4622031)   # approximate minimal enclosing cap centre (16.90 deg)
    for eps, deg in ((Fr(3, 10000), Fr(1, 20)), (Fr(1, 1000), Fr(1, 10)), (Fr(1, 1000), Fr(1, 20))):
        s2lo, _ = s2_bounds(eps, deg)
        k = exact_cap_witness(V, axis, min(s2lo, Fr(1)))
        assert k == 9
    s2_169 = Fr(math.sin(math.radians(16.9)) ** 2)
    print('9-line pose: 9 visible for all four lattices; all 9 within the cap of sine', round(math.sqrt(float(s2_169)), 4),
          'about', axis, ':', exact_cap_witness(V, axis, s2_169))
    for a in LATT:
        print('detector a=%.2f: M\'env=%d, |D_M\'env|=%d' % (a, menv(a), len(lines(menv(a), 'F'))))

def sec_caps():
    print('== cap counts C_M(phi*(eps,delta))')
    res = {}
    for kind in 'PF':
        for M in (20, 50):
            A = lines(M, kind)
            for eps in (Fr(1, 10000), Fr(3, 10000), Fr(1, 1000)):
                row = []
                for deg in (Fr(1, 20), Fr(1, 10), Fr(1, 2), Fr(1), Fr(5)):
                    t = time.time(); r = certify_cap(A, eps, deg)
                    assert r['value'] is not None, (kind, M, eps, deg, r)
                    row.append(r['value']); res[(kind, M, float(eps), float(deg))] = r
                print(f'{kind}{M} eps={float(eps):g}: ', row, flush=True)
    return res

def sec_far():
    print('== spherical far region at eps=1e-3 (targets: exact twin and Sigma-5 scores)')
    eps = 1e-3; se = math.sin(eps / 2)
    for (kind, M, Mp), (T, U) in SPHERE.items():
        A = lines(M, kind); B = lines(Mp, kind)
        s = sigma_float(A, B)
        b = np.array(B, dtype=np.int64)
        sp = sigma_float(B, B)
        _, gT = twin_gap(A, B)
        etaO = 2 * math.asin(math.sin(s / 2) - se) * (1 - 1e-6)
        etaT = 2 * math.asin(min(math.sin(sp / 2), math.sin(gT / 2)) - se) * (1 - 1e-6)
        for mode, tau in (('B', T), ('U', U)):
            t = time.time()
            ok, boxes = far_cover(kind, M, Mp, eps, tau, etaO, etaT if mode == 'U' else None)
            print(f'{kind}({M},{Mp}) {mode} <= {tau}: certified={ok} boxes={boxes} eta1_O={math.degrees(etaO):.3f} '
                  f'eta1_T={math.degrees(etaT):.3f} deg  {time.time()-t:.1f}s', flush=True)
            assert ok

def det_runs(jobs):
    for a, eps, tau, mode, dT in jobs:
        t = time.time(); det = Det(a); se = math.sin(eps / 2)
        etaO = 2 * math.asin(math.sin(det.sigma / 2) - se) * (1 - 1e-6)
        ok, boxes = det_cover(det, eps, tau, etaO, math.radians(dT) if mode == 'U' else None)
        print(f'a={a} eps={eps:g} {mode} (twin exclusion {dT} deg) <= {tau}: certified={ok} boxes={boxes} '
              f'eta1_O={math.degrees(etaO):.3f} deg {time.time()-t:.1f}s', flush=True)

def sec_detB():
    print('== detector, twins included')
    det_runs([(3.52, 1e-3, 5, 'B', None), (3.61, 1e-3, 5, 'B', None), (4.05, 1e-3, 6, 'B', None), (5.43, 1e-3, 7, 'B', None)])

# Twin zones: 0.5 deg is below the near-twin validity radius eta2(1e-3) = 0.5451 deg for Ni, Cu, Al;
# for Si eta2(3e-4) = 0.3668 deg (eta2(1e-3) = 0.3267 deg < 0.5, so the 1e-3 run covers delta >= 0.5 only).
DETU_JOBS = [(3.52, 1e-3, 4, 'U', 0.5), (3.61, 1e-3, 4, 'U', 0.5), (4.05, 1e-3, 4, 'U', 0.5),
             (5.43, 1e-3, 5, 'U', 0.5), (5.43, 3e-4, 4, 'U', 0.36679)]

def sec_detU():
    print('== detector, twins excluded')
    det_runs(DETU_JOBS)

def sec_witness():
    print('== exact physical witnesses')
    for name, tab in WITNESS.items():
        for a, (rel, pose, g) in tab.items():
            g = g or ((1, 0, 0), (0, 1, 0), (0, 0, 1))
            n = pose_count(pose, g, rel, a)
            print(f'{name}: a={a} relative {rel} pose {pose} g={g}: {n} visible exact matches', flush=True)
    for a in LATT:
        A = [p for p, _ in rel_matches((3, 1, 1, 1), a)]
        t = time.time()
        ok, _ = fit_cover(unit(A), [hk for _, hk in rel_matches((3, 1, 1, 1), a)],
                          {3.52: 5, 3.61: 5, 4.05: 6, 5.43: 7}[a], 2 * math.sin(5e-4), a)
        print(f'twin match set fit bound at eps=1e-3, a={a}: certified={ok} ({time.time()-t:.1f}s)')
    ok, _ = fit_cover(unit(lines(50, 'F')), np.zeros(133), 9, 2 * math.sin(5e-4), 3.52, symmetric=True)
    print('full D_50 list: at most 9 lines within 1e-3 rad of the aperture for any pose:', ok)

def sec_visible(n=20000, seed=1):
    print('== visible lines of D_M for uniformly random true orientations (sampled)')
    rng = np.random.default_rng(seed)
    q = rng.normal(size=(n, 4)); q /= np.linalg.norm(q, axis=1)[:, None]; R = qmat(q)
    for M in (50, 100, 150, 200):
        A = lines(M, 'F'); P = unit(A); H = np.array([height(h, 'F') for h in A], float)
        for a in LATT:
            V = np.einsum('nij,pj->npi', R, P)
            t = ray(V)
            ok = (t[..., 2] > 0) & (DIST * np.maximum(np.abs(t[..., 0]), np.abs(t[..., 1])) <= WID * t[..., 2])
            ok &= t[..., 0] <= edge_of(H, a)[None, :]
            cnt = ok.sum(1)
            qs = np.percentile(cnt, [10, 25, 50, 75, 90, 99])
            print(f'M={M} ({len(A)} lines) a={a}: mean {cnt.mean():.2f}, quantiles 10/25/50/75/90/99% = {qs}, '
                  f'max seen {cnt.max()}', flush=True)

SECTIONS = dict(exact=sec_exact, caps=sec_caps, far=sec_far, detB=sec_detB, detU=sec_detU,
                witness=sec_witness, visible=sec_visible)

if __name__ == '__main__':
    args = sys.argv[1:] or ['exact']
    if 'all' in args: args = list(SECTIONS)
    for a in args:
        t = time.time(); SECTIONS[a](); print(f'[{a}: {time.time()-t:.1f} s]', flush=True)
