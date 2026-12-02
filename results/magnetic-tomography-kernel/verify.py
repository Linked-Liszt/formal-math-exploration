"""Exact checks for results/magnetic-tomography-kernel (proving run R5, 2026-11-29).

Default run (standard library only, exact rational arithmetic, about 1 minute):
  python3 results/magnetic-tomography-kernel/verify.py
Optional floating-point evidence (needs numpy and scipy; about 1 minute):
  uv run --with numpy --with scipy python results/magnetic-tomography-kernel/verify.py --numerics
Optional fully symbolic determinants (needs sympy; a few minutes):
  uv run --with sympy python results/magnetic-tomography-kernel/verify.py --sympy

Exact part
  1. Piecewise-constant witnesses on the cube [-1,1]^3 cut into 48 Kuhn tetrahedra: the cube hedgehog
     H = grad |x|_inf (unit, six outward pyramids) has zero line integral on every line tested; the unit pair
     m+- = +-(3/5) H + (4/5) L (L = in-plane flux-closure field) has identical data; both unit, different.
  2. Lattice witness (also in Check.lean): six voxels, vectors of length 5, identical line sums along the nine
     directions e_i, e_i +- e_j; the four body diagonals tested.
  3. Linear-dichroic tomography (TRF-04): exact per-frequency ranks for 1..6 tilt series and four channel sets,
     the XMCD row, exceptional frequencies, the two-tilt kernel tensor, the closed-form determinants.
Numerics part (floating point, evidence only)
  4. Flow-line fates for twisted Bloch points R_gamma x/|x| in the unit ball.
  5. The smooth torus pair: unit length, difference is a gradient, equal line data by quadrature.
  6. Method of characteristics for a partner of R_gamma x/|x| with flipped boundary branch.
"""
import itertools, random, sys, time
from fractions import Fraction as F

T0 = time.time()
rnd = random.Random(20261129)

# ---------------------------------------------------------------- 1. Kuhn-tetrahedra witnesses (exact)
PERMS = list(itertools.permutations(range(3)))
SIGNS = list(itertools.product((1, -1), repeat=3))
TETS = [(s, p) for s in SIGNS for p in PERMS]          # T(s,p) = {s_i x_i >= 0, |x_p0| >= |x_p1| >= |x_p2|, |x|_inf <= 1}

def tet_ineqs(s, p):
    i, j, k = p
    L = []
    for a in range(3):
        c = [0, 0, 0]; c[a] = s[a]; L.append((c, 0))
    c = [0, 0, 0]; c[i] += s[i]; c[j] -= s[j]; L.append((c, 0))
    c = [0, 0, 0]; c[j] += s[j]; c[k] -= s[k]; L.append((c, 0))
    c = [0, 0, 0]; c[i] = -s[i]; L.append((c, 1))
    return L

INEQ = {t: tet_ineqs(*t) for t in TETS}

def chord(x0, th, L):
    """length (in the parameter t) of {t : x0 + t th satisfies all c.x + c0 >= 0}."""
    lo = hi = None
    for c, c0 in L:
        a = c[0]*th[0] + c[1]*th[1] + c[2]*th[2]
        b = c[0]*x0[0] + c[1]*x0[1] + c[2]*x0[2] + c0
        if a == 0:
            if b < 0: return F(0)
            continue
        r = F(-b) / a
        if a > 0: lo = r if lo is None or r > lo else lo
        else: hi = r if hi is None or r < hi else hi
    return max(F(0), hi - lo)

def hedge(s, p):
    v = [0, 0, 0]; v[p[0]] = s[p[0]]; return v
def landau(s, p):
    return [0, s[0], 0] if p.index(0) < p.index(1) else [-s[1], 0, 0]
def mplus(s, p):  return [F(3, 5)*a + F(4, 5)*b for a, b in zip(hedge(s, p), landau(s, p))]
def mminus(s, p): return [-F(3, 5)*a + F(4, 5)*b for a, b in zip(hedge(s, p), landau(s, p))]

def line_data(field, x0, th):
    tot = F(0)
    for t in TETS:
        m = field(*t)
        mt = m[0]*th[0] + m[1]*th[1] + m[2]*th[2]
        if mt != 0:
            tot += mt * chord(x0, th, INEQ[t])
    return tot

def part1():
    for t in TETS:
        assert sum(a*a for a in hedge(*t)) == 1
        assert sum(a*a for a in mplus(*t)) == 1 and sum(a*a for a in mminus(*t)) == 1
        assert sum(a*b for a, b in zip(hedge(*t), landau(*t))) == 0
        assert mplus(*t) != mminus(*t)
    # the potential |x|_inf - 1 is linear on each tetrahedron with gradient hedge: check at the 4 vertices
    for s, p in TETS:
        verts = [[0, 0, 0]]
        v = [0, 0, 0]
        for q in p:
            v = v[:]; v[q] = s[q]; verts.append(v)
        g = hedge(s, p)
        for v in verts:
            assert max(abs(c) for c in v) - 1 == sum(a*b for a, b in zip(g, v)) - 1
    n_lines = n_nonzero = 0
    for _ in range(1500):                     # random rational lines
        th = [F(rnd.randint(-9, 9), rnd.randint(1, 5)) for _ in range(3)]
        if all(c == 0 for c in th): continue
        x0 = [F(rnd.randint(-30, 30), rnd.randint(1, 23)) for _ in range(3)]
        assert line_data(hedge, x0, th) == 0
        dp, dm = line_data(mplus, x0, th), line_data(mminus, x0, th)
        assert dp == dm
        n_lines += 1; n_nonzero += dp != 0
    dirs13 = [d for d in itertools.product((-1, 0, 1), repeat=3) if d > (0, 0, 0)]
    grid = [F(k, 4) for k in range(-4, 5)]
    for d in dirs13:                          # lattice lines through points of a 1/4-grid
        for x0 in itertools.product(grid, repeat=3):
            assert line_data(hedge, list(x0), list(d)) == 0
            assert line_data(mplus, list(x0), list(d)) == line_data(mminus, list(x0), list(d))
            n_lines += 1
    print(f'1. Kuhn-tetrahedra witnesses: 48 tetrahedra, unit fields, potential |x|_inf - 1 linear on each;'
          f' {n_lines} lines checked exactly (cube hedgehog data 0, m+ and m- equal; {n_nonzero} random lines with'
          f' nonzero data)')

# ---------------------------------------------------------------- 2. lattice witness (exact)
W = {(1, 0, 0): (-1, 0, 0), (-1, 0, 0): (1, 0, 0), (0, 1, 0): (0, -1, 0), (0, -1, 0): (0, 1, 0),
     (0, 0, 1): (0, 0, -1), (0, 0, -1): (0, 0, 1)}                   # unit vectors pointing to the origin
A = {(1, 0, 0): (0, 1, 0), (-1, 0, 0): (0, -1, 0), (0, 1, 0): (-1, 0, 0), (0, -1, 0): (1, 0, 0),
     (0, 0, 1): (1, 0, 0), (0, 0, -1): (1, 0, 0)}                    # perpendicular unit vectors
M_IN = {y: tuple(4*a + 3*w for a, w in zip(A[y], W[y])) for y in W}
M_OUT = {y: tuple(4*a - 3*w for a, w in zip(A[y], W[y])) for y in W}

def lattice_sum(M, d, x):
    return sum(sum(c*e for c, e in zip(M.get(tuple(xi + k*di for xi, di in zip(x, d)), (0, 0, 0)), d))
               for k in range(-6, 7))

def part2():
    nine = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1)]
    diag = [(1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)]
    box = list(itertools.product(range(-3, 4), repeat=3))
    for y in W:
        assert sum(c*c for c in M_IN[y]) == 25 == sum(c*c for c in M_OUT[y]) and M_IN[y] != M_OUT[y]
    for d in nine:
        for x in box:
            assert lattice_sum(M_IN, d, x) == lattice_sum(M_OUT, d, x)
    nz = sum(lattice_sum(M_IN, d, x) != 0 for d in nine for x in box)
    sep = sorted({d for d in diag for x in box if lattice_sum(M_IN, d, x) != lattice_sum(M_OUT, d, x)})
    # the difference is 6 x the central-difference gradient of the point mass at the origin
    for y in itertools.product(range(-3, 4), repeat=3):
        dlt = lambda z: 1 if z == (0, 0, 0) else 0
        g = tuple(dlt(tuple(y[j] + (1 if j == i else 0) for j in range(3))) -
                  dlt(tuple(y[j] - (1 if j == i else 0) for j in range(3))) for i in range(3))
        diff = tuple(a - b for a, b in zip(M_IN.get(y, (0, 0, 0)), M_OUT.get(y, (0, 0, 0))))
        assert diff == tuple(6*c for c in g)
    print(f'2. lattice witness: lengths 5, different at all 6 voxels, identical sums on every lattice line of the 9'
          f' directions through a 7^3 box ({nz} base points with nonzero data); body diagonals that separate: {sep}')

# ---------------------------------------------------------------- 3. dichroic ranks (exact)
def rank(rows):
    M = [list(r) for r in rows]
    rk, col, n = 0, 0, (len(M[0]) if M else 0)
    while rk < len(M) and col < n:
        piv = next((i for i in range(rk, len(M)) if M[i][col] != 0), None)
        if piv is None: col += 1; continue
        M[rk], M[piv] = M[piv], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][col] != 0:
                f = M[i][col] / M[rk][col]
                M[i] = [a - f*b for a, b in zip(M[i], M[rk])]
        rk += 1; col += 1
    return rk

def det(M):
    M = [list(map(F, r)) for r in M]; n = len(M); d = F(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if M[i][c] != 0), None)
        if piv is None: return F(0)
        if piv != c: M[c], M[piv] = M[piv], M[c]; d = -d
        d *= M[c][c]
        for i in range(c + 1, n):
            f = M[i][c] / M[c][c]
            M[i] = [a - f*b for a, b in zip(M[i], M[c])]
    return d

def dot(u, v): return sum(a*b for a, b in zip(u, v))
def cross(u, v): return [u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0]]
def qrow(e, f=None):           # coefficients of e^T S f in (Sxx, Sxy, Sxz, Syy, Syz, Szz)
    f = e if f is None else f
    return [e[0]*f[0], e[0]*f[1]+e[1]*f[0], e[0]*f[2]+e[2]*f[0], e[1]*f[1], e[1]*f[2]+e[2]*f[1], e[2]*f[2]]
TL = [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [-1, 0, 0, -1, 0]]
def to_traceless(r): return [sum(r[i]*TL[i][j] for i in range(6)) for j in range(5)]

def tilt(t, xi):
    a = [F(t), F(1), F(0)]
    h = [dot(a, a)*x - dot(a, xi)*c for x, c in zip(xi, a)]
    return a, h, cross(a, xi)

def channel_rows(ts, xi, ch):
    R = []
    for t in ts:
        a, h, d = tilt(t, xi)
        H, V, X = qrow(h), qrow(a), qrow(h, a)
        if 'H' in ch: R.append(H)
        if 'V' in ch: R.append(V)
        if 'X' in ch: R.append(X)
        if 'D' in ch: R.append([dot(a, a)*p - dot(h, h)*q for p, q in zip(H, V)])
    return R

def part3():
    TS = [F(-1, 2), F(0), F(1, 2), F(2), F(-3), F(1, 3)]
    table = {}
    for ch, tl in (('HV', False), ('HVX', False), ('D', True), ('DX', True)):
        out = []
        for k in range(1, 7):
            best = 0
            for _ in range(4):
                xi = [F(rnd.randint(1, 40), 7), F(rnd.randint(-40, 40), 11), F(rnd.randint(1, 40), 13)]
                R = channel_rows(TS[:k], xi, ch)
                if tl: R = [to_traceless(r) for r in R]
                best = max(best, rank(R))
            out.append(best)
        table[ch] = out
    xm = []
    for k in range(1, 7):
        xi = [F(3), F(-5), F(7)]
        xm.append(rank([tilt(t, xi)[2] for t in TS[:k]]))
    print('3. per-frequency ranks, tilt series k = 1..6 (exact, random rational frequencies):')
    print(f'   H and V separately (of 6)        {table["HV"]}')
    print(f'   H, V, 45 (of 6)                  {table["HVX"]}')
    print(f'   H - V only (traceless, of 5)     {table["D"]}')
    print(f'   H - V and 45 - 135 (of 5)        {table["DX"]}')
    print(f'   XMCD (vector, of 3)              {xm}')
    assert table == {'HV': [2, 4, 6, 6, 6, 6], 'HVX': [3, 5, 6, 6, 6, 6], 'D': [1, 2, 3, 4, 5, 5],
                     'DX': [2, 4, 5, 5, 5, 5]} and xm == [1, 2, 2, 2, 2, 2]
    # closed forms
    for _ in range(200):
        t1, t2, t3 = (F(rnd.randint(-20, 20), rnd.randint(1, 9)) for _ in range(3))
        xi = [F(rnd.randint(-20, 20), rnd.randint(1, 9)) for _ in range(3)]
        d6 = det(channel_rows([t1, t2, t3], xi, 'HV'))
        f6 = -8 * xi[2]**4 * (xi[0]**2 + xi[1]**2) * ((t1-t2)*(t1-t3)*(t2-t3))**2 * (1+t1**2)*(1+t2**2)*(1+t3**2)
        assert d6 == f6
        H = [tilt(t, xi)[1] for t in (t1, t2, t3)]
        assert det(H) == xi[2]*(xi[0]**2 + xi[1]**2)*(t1-t2)*(t1-t3)*(t2-t3)
    ratios = set()
    for _ in range(40):
        xi = [F(rnd.randint(-20, 20), rnd.randint(1, 9)) for _ in range(3)]
        if xi[2] == 0 or xi[0] == xi[1] == 0: continue
        d5 = det([to_traceless(r) for r in channel_rows([0, F(1, 2), F(-1, 2), 2, -2], xi, 'D')])
        ratios.add(d5 / (xi[2]**4 * (xi[0]**2 + xi[1]**2)**3))
    assert len(ratios) == 1 and 0 not in ratios
    # exceptional frequencies
    xi_plane = [F(2), F(3), F(0)]; xi_normal = [F(0), F(0), F(1)]
    r_plane = rank(channel_rows([F(-1, 2), 0, F(1, 2)], xi_plane, 'HVX'))
    r_normal = rank(channel_rows([F(-1, 2), 0, F(1, 2)], xi_normal, 'HV'))
    # two-tilt kernel: K = sym((a1 x xi)(a2 x xi)^T) annihilated by H, V, 45 of both tilts
    for _ in range(100):
        xi = [F(rnd.randint(-20, 20), rnd.randint(1, 9)) for _ in range(3)]
        t1, t2 = F(rnd.randint(-9, 9), 4), F(rnd.randint(-9, 9), 3)
        if t1 == t2: continue
        d1, d2 = cross([t1, 1, 0], xi), cross([t2, 1, 0], xi)
        K = [2*d1[0]*d2[0], d1[0]*d2[1]+d1[1]*d2[0], d1[0]*d2[2]+d1[2]*d2[0], 2*d1[1]*d2[1],
             d1[1]*d2[2]+d1[2]*d2[1], 2*d1[2]*d2[2]]          # (Sxx, Sxy, Sxz, Syy, Syz, Szz) of K
        for r in channel_rows([t1, t2], xi, 'HVX'):
            assert dot(r, K) == 0
    print(f'   closed forms checked on 200 random rational configurations: det(HV, 3 tilts) ='
          f' -8 xi3^4 (xi1^2+xi2^2) prod(ti-tj)^2 prod(1+ti^2); det[h1 h2 h3] = xi3 (xi1^2+xi2^2) prod(ti-tj)')
    print(f'   H - V only, five tilts: det / (xi3^4 (xi1^2+xi2^2)^3) constant on 40 random frequencies: {ratios}')
    print(f'   exceptional: xi in the sample plane, three tilts H,V,45: rank {r_plane} of 6;'
          f' xi along the normal, three tilts H,V: rank {r_normal} of 6')
    print('   two-tilt kernel K = sym((a1 x xi)(a2 x xi)^T) annihilated by H, V, 45 of both tilts (100 cases)')

# ---------------------------------------------------------------- numerics (floating point)
def numerics():
    import numpy as np
    from scipy.integrate import solve_ivp, quad
    g = np.random.default_rng(11)
    def Rz(a):
        c, s = np.cos(a), np.sin(a); return np.array([[c, -s, 0], [s, c, 0], [0, 0, 1.0]])
    def fate(R, x0, sign):
        f = lambda t, x: sign * (R @ x) / np.linalg.norm(x)
        e1 = lambda t, x: np.linalg.norm(x) - 1.0; e1.terminal = True
        e2 = lambda t, x: np.linalg.norm(x) - 1e-4; e2.terminal = True
        sol = solve_ivp(f, (0, 50), x0, events=[e1, e2], rtol=1e-9, atol=1e-12, max_step=0.01)
        return 'exit' if sol.t_events[0].size else ('centre' if sol.t_events[1].size else 'trapped')
    print('4. flow-line fates (forward, backward) of 60 random points, m = R x/|x| in the unit ball:')
    for name, R in [('gamma=0 (hedgehog)', Rz(0)), ('gamma=60', Rz(np.pi/3)), ('gamma=90', Rz(np.pi/2)),
                    ('gamma=112', Rz(np.deg2rad(112))), ('gamma=180', Rz(np.pi)), ('diag(1,1,-1)', np.diag([1, 1, -1.0]))]:
        cnt = {}
        for _ in range(60):
            while True:
                x0 = g.uniform(-1, 1, 3)
                if 0.05 < np.linalg.norm(x0) < 0.95: break
            k = (fate(R, x0, 1), fate(R, x0, -1)); cnt[k] = cnt.get(k, 0) + 1
        print(f'   {name:20s} {cnt}')
    R0, s0, Am = 1.0, 0.5, 0.25
    fp = lambda s: -8*Am*s/s0**2 * max(0.0, 1 - s**2/s0**2)**3
    def phi(x):
        s = np.hypot(np.hypot(x[0], x[1]) - R0, x[2]); return Am*max(0.0, 1 - s**2/s0**2)**4
    def pair(x):
        rho = np.hypot(x[0], x[1]); s = np.hypot(rho - R0, x[2])
        ephi = np.array([-x[1], x[0], 0.0])/rho
        if s >= s0:
            tt = min(max((rho - 0.2)/0.2, 0), 1); beta = (np.pi/2)*(1 - tt*tt*(3 - 2*tt))
            b = np.cos(beta)*ephi + np.sin(beta)*np.array([0, 0, 1.0]); return b, b
        shat = np.array([(rho - R0)*x[0]/rho, (rho - R0)*x[1]/rho, x[2]])/s
        q = fp(s); c = np.sqrt(1 - q*q/4)
        return c*ephi - (q/2)*shat, c*ephi + (q/2)*shat
    dev = gerr = 0.0
    for _ in range(2000):
        x = g.uniform(-1.6, 1.6, 3); m, mp = pair(x)
        dev = max(dev, abs(np.linalg.norm(m) - 1), abs(np.linalg.norm(mp) - 1))
        fd = np.array([(phi(x + 1e-5*e) - phi(x - 1e-5*e))/2e-5 for e in np.eye(3)])
        gerr = max(gerr, np.abs(mp - m - fd).max())
    dd = []; mag = []
    for _ in range(30):
        th = g.normal(size=3); th /= np.linalg.norm(th); x0 = g.uniform(-1.2, 1.2, 3); x0 -= (x0 @ th)*th
        I0 = quad(lambda t: pair(x0 + t*th)[0] @ th, -3, 3, limit=400, epsabs=1e-11)[0]
        I1 = quad(lambda t: pair(x0 + t*th)[1] @ th, -3, 3, limit=400, epsabs=1e-11)[0]
        dd.append(abs(I0 - I1)); mag.append(abs(I0))
    print(f'5. torus pair: max ||m|-1|, ||m\'|-1| = {dev:.1e}; max |(m\'-m) - grad phi| = {gerr:.1e};'
          f' 30 lines: max |Pm - Pm\'| = {max(dd):.1e}, median |Pm| = {np.median(mag):.2f}')
    def chars(gamma, n=41, smax=12.0):
        c, s = np.cos(gamma), np.sin(gamma); R = np.array([[c, -s, 0], [s, c, 0], [0, 0, 1.0]])
        def rhs(t, y):
            x, P = y[:3], y[3:]; r = np.linalg.norm(x); xh = x/r
            return np.concatenate([R @ xh + P, -((np.eye(3) - np.outer(xh, xh)) @ (R.T @ P))/r])
        ev = lambda t, y: np.linalg.norm(y[:3]) - 1e-3; ev.terminal = True
        back = centre = 0
        for u0 in np.linspace(0.02, 0.98, n):
            x0 = np.array([np.sqrt(1 - u0**2), 0, u0]); P0 = -2*((R @ x0) @ x0)*x0
            sol = solve_ivp(rhs, (0, smax), np.concatenate([x0, P0]), events=ev, rtol=1e-10, atol=1e-12, max_step=0.005)
            r = np.linalg.norm(sol.y[:3], axis=0)
            centre += sol.t_events[0].size > 0
            back += bool(np.any((r[1:] > 1) & (r[:-1] <= 1)))
        return centre, back, n
    print('6. characteristics from the sphere with the flipped branch P0 = -2(m.n)n (41 starting latitudes):')
    for deg in (0, 30, 60, 80):
        c_, b_, n_ = chars(np.deg2rad(deg))
        print(f'   gamma={deg:2d}: reach the centre {c_}/{n_}; return to the sphere (phi > 0 there) {b_}/{n_}')

def symbolic():
    import sympy as sp
    x1, x2, x3, p = sp.symbols('x1 x2 x3 phi', real=True)
    t = sp.symbols('t1:4', real=True)
    xi = sp.Matrix([x1, x2, x3])
    def q_row(e, f=None):
        f = e if f is None else f
        M = (e*f.T + f*e.T)/2
        return [M[0, 0], 2*M[0, 1], 2*M[0, 2], M[1, 1], 2*M[1, 2], M[2, 2]]
    rows = []
    for tk in t:
        a = sp.Matrix([tk, 1, 0]); h = (a.T*a)[0]*xi - (a.T*xi)[0]*a
        rows += [q_row(h), q_row(a)]
    d = sp.factor(sp.Matrix(rows).det(method='berkowitz'))
    print('7. symbolic: det(H,V; three tilts) =', d)
    c = sp.symbols('c1:6', real=True)
    S = sp.Matrix([[c[0], c[1], c[2]], [c[1], c[3], c[4]], [c[2], c[4], -c[0]-c[3]]])
    a = sp.Matrix([sp.sin(p), sp.cos(p), 0])
    q = lambda u, v=None: (u.T*S*(u if v is None else v))[0]
    ax = (a.T*xi)[0]
    G = q(xi) - 2*ax*q(xi, a) + (2*ax**2 - (xi.T*xi)[0])*q(a)     # |h|^2 (q(h^) - q(a)), H - V channel
    z = sp.symbols('z')
    Gz = sp.expand(sp.simplify(sp.expand(sp.expand(G).rewrite(sp.exp)).subs(sp.exp(sp.I*p), z)))
    P = sp.Poly(sp.expand(Gz*z**4), z)
    print('   H - V channel as a function of the tilt angle: exponents of e^{i phi} present:',
          sorted(m[0] - 4 for m in P.monoms()))
    R = []
    for k in (4, 6, 8):
        ck = sp.expand(P.coeff_monomial(z**k))
        for part in ([sp.re, sp.im] if k != 4 else [sp.re]):
            R.append([sp.diff(sp.expand(part(ck)), ci) for ci in c])
    print('   det of the map (traceless S) -> (five Fourier coefficients) =', sp.factor(sp.Matrix(R).det()))

if __name__ == '__main__':
    part1(); part2(); part3()
    print(f'exact part done in {time.time() - T0:.1f} s')
    if '--sympy' in sys.argv:
        symbolic()
    if '--numerics' in sys.argv:
        numerics()
        print(f'all done in {time.time() - T0:.1f} s')
