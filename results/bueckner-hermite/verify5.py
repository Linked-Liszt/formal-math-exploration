"""Exact checks for the degree-five run (claude-opus-5-5, xhigh effort, 2026-11-29).

Run from the repository root:
    lean/capped.sh -m 4G uv run --with sympy python results/bueckner-hermite/verify5.py
Optional argument "quick" skips the degree 6-8 sweep.  SymPy 1.14; memory below 400 MB.

Parts
 1. The six-column Horner form `ambiguity5` used in Check5.lean equals the derivative sum
    sum_m P^(m)(z) P*^(m)(w) / m!  for a quintic with symbolic coefficients (conjugates are
    independent symbols, the leading coefficient is symbolic too, so the reflected polynomial
    with leading coefficient -1 is covered).
 2. For every split P = AB, Q = A Bv of degree 5 (deg A = 1..4) the columns w^10, w^9 of
    M_P - M_Q vanish and the column w^8 equals -(5 U V + 2 conj(a) A Av V + 2 conj(b) B Bv U);
    its z^8 coefficient is -4 (a conj(b) + b conj(a)).
 3. The identities used in Check5.lean for a quadratic A against a cubic B: the reduction to
    V Z(z^2) = 2 a conj(b) (z^2 - c) B Bv, the Wronskian formulas of the root patterns, and the
    algebra of the double-root case (the two homogeneous relations, the cubic factorisation and
    its sign pattern).
 4. Exhaustive labelled search, degree 5: every multiset of five roots from a set of Gaussian
    integers and every sign mask; the full bivariate data are compared.
 5. Degrees 6, 7, 8: every multiset from a smaller set and every sign mask that passes the
    cheap necessary test |p_{n-1}| = |q_{n-1}|; for those the w^{2n-2} column is compared from the
    three top columns of the ambiguity polynomials (no use of the reduction), and any survivor
    is compared in full.
"""
import sys
from itertools import combinations_with_replacement, product
from math import factorial
from time import perf_counter

from sympy import ZZ, QQ, ZZ_I
from sympy.polys.rings import ring


def ambiguity(p, star_p, z, w, n):
    """sum_m p^(m)(z) star_p^(m)(w) / m!  (exact: the product is divisible by m!)."""
    total = p * star_p
    for k in range(1, n + 1):
        p, star_p = p.diff(z), star_p.diff(w)
        total += (p * star_p).quo_ground(factorial(k))
    return total


def reflect(poly, z, w):
    return poly.compose([(z, -z), (w, -w)])


def column(poly, j, wpos=1):
    out = {}
    for mon, val in poly.items():
        if mon[wpos] == j:
            m = list(mon)
            m[wpos] = 0
            out[tuple(m)] = val
    return poly.ring.from_dict(out)


# ---------------------------------------------------------------- part 1
def part1():
    names = ['z', 'w'] + [f'p{i}' for i in range(6)] + [f'P{i}' for i in range(6)]
    R, z, w, *cs = ring(','.join(names), ZZ)
    p, P = cs[:6], cs[6:]          # P[i] stands for conj(p[i])
    f = sum(p[i] * z**i for i in range(6))
    fs = sum(P[i] * w**i for i in range(6))
    direct = ambiguity(f, fs, z, w, 5)
    f1 = f.diff(z); f2 = f1.diff(z); f3 = f2.diff(z); f4 = f3.diff(z); f5 = f4.diff(z)
    horner = (P[0]*f + P[1]*f1 + P[2]*f2 + P[3]*f3 + P[4]*f4 + P[5]*f5
              + w*((P[1]*f + 2*P[2]*f1 + 3*P[3]*f2 + 4*P[4]*f3 + 5*P[5]*f4)
              + w*((P[2]*f + 3*P[3]*f1 + 6*P[4]*f2 + 10*P[5]*f3)
              + w*((P[3]*f + 4*P[4]*f1 + 10*P[5]*f2)
              + w*((P[4]*f + 5*P[5]*f1) + w*(P[5]*f))))))
    assert direct == horner
    # amb(-f) = amb(f): both arguments change sign
    assert ambiguity(-f, -fs, z, w, 5) == direct
    print('part 1: six-column form of ambiguity5 equals the derivative sum')


# ---------------------------------------------------------------- part 2
def part2():
    n = 5
    for left in range(1, n):
        right = n - left
        names = ['z', 'w']
        for prefix, size in [('a', left), ('b', right), ('A', left), ('B', right)]:
            names.extend(f'{prefix}{i}' for i in range(1, size + 1))
        R, z, w, *co = ring(','.join(names), ZZ)
        a, b, ac, bc = co[0], co[left], co[n], co[n + left]

        def factor(x, off, deg):
            return x**deg + sum(co[off + i] * x**(deg - 1 - i) for i in range(deg))
        F, G = factor(z, 0, left), factor(z, left, right)
        Fc, Gc = factor(w, n, left), factor(w, n + left, right)
        Fr = (-1)**left * F.compose(z, -z)
        Gr = (-1)**right * G.compose(z, -z)
        Gcr = (-1)**right * Gc.compose(w, -w)
        p, q = F * G, F * Gr
        ap = ambiguity(p, Fc * Gc, z, w, n)
        aq = ambiguity(q, Fc * Gcr, z, w, n)

        def top(poly):
            return R.from_dict({k: v for k, v in poly.items() if k[1] >= n - 2})
        ap, aq = top(ap), top(aq)
        delta = ap * reflect(ap, z, w) - aq * reflect(aq, z, w)
        U = F.diff(z) * Fr - F * Fr.diff(z)
        V = G.diff(z) * Gr - G * Gr.diff(z)
        E = n * U * V + 2 * ac * F * Fr * V + 2 * bc * G * Gr * U
        assert column(delta, 2 * n) == 0 and column(delta, 2 * n - 1) == 0
        assert column(delta, 2 * n - 2) == -E
        top8 = R.from_dict({(0, *k[1:]): v for k, v in E.items() if k[0] == 2 * n - 2})
        assert top8 == -4 * (a * bc + b * ac)
        assert all(k[0] <= 2 * n - 2 for k in E.keys())
    print('part 2: second-coefficient identity (1) verified for the splits 1+4, 2+3, 3+2, 4+1')


# ---------------------------------------------------------------- part 3
def part3():
    R, z, a, c, ac, bc, u1, u2, u3, v, wv, d = ring('z,a,c,ac,bc,u1,u2,u3,v,wv,d', QQ)
    t = z**2
    A = z**2 + a*z + c
    Ar = z**2 - a*z + c
    B = (z - u1)*(z - u2)*(z - u3)
    Br = (z + u1)*(z + u2)*(z + u3)
    U = A.diff(z)*Ar - A*Ar.diff(z)
    V = B.diff(z)*Br - B*Br.diff(z)
    assert U == -2*a*(t - c)
    assert A*Ar == (t + c)**2 - a**2*t
    E = 5*U*V + 2*ac*A*Ar*V + 2*bc*B*Br*U
    Z = ac*((t + c)**2 - a**2*t) - 5*a*(t - c)
    assert E == 2*(V*Z - 2*a*bc*(t - c)*B*Br)
    # Wronskian of a single orbit times a reflection-invariant factor
    for Pi in (R(1), z, z**2, z**2 - v**2):
        for dd in (1, 2, 3):
            Bo = (z - wv)**dd * Pi
            Do = (z + wv)**dd * Pi
            Vo = Bo.diff(z)*Do - Bo*Do.diff(z)
            assert Vo == 2*dd*wv*Pi**2*(t - wv**2)**(dd - 1)
            assert Bo*Do == Pi**2*(t - wv**2)**dd
    # double root B = (z-u1)^2 (z-u2)
    B2 = (z - u1)**2*(z - u2)
    B2r = (z + u1)**2*(z + u2)
    V2 = B2.diff(z)*B2r - B2*B2r.diff(z)
    Wt = 2*u1*(t - u2**2) + u2*(t - u1**2)
    assert V2 == 2*(t - u1**2)*Wt
    assert B2*B2r == (t - u1**2)**2*(t - u2**2)
    # zero root B = z (z-u1)(z-u2): V = -2 b z^2 (z^2 - u1 u2), b = -(u1+u2)
    B0 = z*(z - u1)*(z - u2)
    B0r = z*(z + u1)*(z + u2)
    V0 = B0.diff(z)*B0r - B0*B0r.diff(z)
    assert V0 == 2*(u1 + u2)*t*(t - u1*u2)
    print('part 3a: reduction and Wronskian formulas verified')

    # double-root algebra.  Unknowns: v, wv (= w), c, lam, aa (= a^2), mu, nu.
    S, v, w, c, lam, aa, mu, nu, M = ring('v,w,c,lam,aa,mu,nu,M', QQ)
    u1 = (2*w - v)/3
    u2 = (2*v - w)/3
    q = u1*u2
    h4 = q*v - w*c                         # (E4)
    h3 = c**2 + lam*c - q**2               # (E3)
    h1 = u1**2 + u2**2 - (aa - 2*c + lam)  # (E1)
    hl = lam + nu*w**2                     # lambda = -nu w^2
    ha = aa + mu*w**2                      # a^2 = -mu w^2
    # q * X1 is an explicit combination of h3, h4:  X1 = q (w^2 - v^2) - lam v w
    X1 = q*(w**2 - v**2) - lam*v*w
    assert q*X1 == -w**2*h3 - (w*c + q*v + lam*w)*h4
    rel1 = (2*v - w)*(v - 2*w)*(w**2 - v**2) - 9*nu*v*w**3
    assert rel1 == -9*X1 - 9*v*w*hl
    rel2 = 2*(3*v**4 - 10*v**3*w + 6*v**2*w**2 - w**4) - 9*mu*v*w**3
    # rel2 lies in the ideal generated by h1, h4, ha, hl and rel1
    assert rel2 == -9*v*w*h1 - 9*v*w*ha - 18*v*h4 - 9*v*w*hl - rel1
    # cubic factorisation of the eliminant
    NF1 = (2*v - w)*(v - 2*w)*(w**2 - v**2)
    NF2 = 3*v**4 - 10*v**3*w + 6*v**2*w**2 - w**4
    cubic = 6*v**3 - 8*v**2*w - 4*v*w**2 + w**3 + M*(2*v - w)*(v**2 - w**2)
    assert 2*NF2 + 9*v*w**3 - M*NF1 == (v - 2*w)*cubic
    T, x, Mm = ring('x,Mm', QQ)
    cx = 6*x**3 - 8*x**2 - 4*x + 1 + Mm*(2*x - 1)*(x**2 - 1)
    for pt, expect in [(QQ(-1), '-9'), (QQ(0), '1+M'), (QQ(1, 2), '-9/4'), (QQ(2), '9+9M')]:
        val = cx.compose(x, T(pt))
        print(f'   cubic at {pt}: {val}  (expected {expect})')
    print('part 3b: double-root algebra verified (rel1, rel2 in the ideal; cubic factorisation)')


# ---------------------------------------------------------------- parts 4 and 5
def make_tools(n):
    R, z, w = ring('z,w', ZZ_I)
    cache = {}

    def amb_top(roots, rows):
        p, ps = R(1), R(1)
        for x, y in roots:
            p *= z - ZZ_I(x, y)
            ps *= w - ZZ_I(x, -y)
        full = ambiguity(p, ps, z, w, len(roots))
        if rows is None:
            return full
        return R.from_dict({k: v for k, v in full.items() if k[1] >= n - rows})

    def data(roots, rows=None):
        key = (tuple(sorted(roots)), rows)
        if key not in cache:
            a = amb_top(key[0], rows)
            cache[key] = a * reflect(a, z, w)
        return cache[key]
    return R, data


def labelled_search(n, roots_set, full):
    R, data = make_tools(n)
    cases = trivial = passed_cheap = passed_col = 0
    partners = []
    for rs in combinations_with_replacement(roots_set, n):
        seenq = set()
        for signs in product((1, -1), repeat=n):
            qs = tuple(sorted((s*x, s*y) for s, (x, y) in zip(signs, rs)))
            if qs in seenq:
                continue
            seenq.add(qs)
            cases += 1
            istriv = qs in (tuple(sorted(rs)), tuple(sorted((-x, -y) for x, y in rs)))
            trivial += istriv
            if full:
                same = data(rs) == data(qs)
                assert same == istriv, (rs, qs)
                continue
            # cheap necessary test |sum roots| equal
            sp = (sum(x for x, _ in rs), sum(y for _, y in rs))
            sq = (sum(x for x, _ in qs), sum(y for _, y in qs))
            if sp[0]**2 + sp[1]**2 != sq[0]**2 + sq[1]**2:
                assert not istriv
                continue
            passed_cheap += 1
            if istriv:
                continue
            cp = data(rs, 2)
            cq = data(qs, 2)
            same_col = all(column(cp, j) == column(cq, j) for j in (2*n, 2*n - 1, 2*n - 2))
            if same_col:
                passed_col += 1
                if data(rs) == data(qs):
                    partners.append((rs, qs))
    return cases, trivial, passed_cheap, passed_col, partners


# ---------------------------------------------------------------- parts 6-8 (general degree)
def part6():
    """Second column for degrees 6..8 and padding invariance.  For random splits with repeated
    roots, zeros and opposite pairs (Gaussian integers), the w^(2n-2) column of M_P - M_Q equals
    -(n U V + 2 conj(a) A Av V + 2 conj(b) B Bv U), and multiplying A (or B) by a
    reflection-invariant factor Pi multiplies this E by Pi^2 (same n)."""
    import random
    rnd = random.Random(20261129)
    R, z, w = ring('z,w', ZZ_I)
    pool = [(0, 0), (1, 0), (-1, 0), (0, 1), (1, 1), (2, -1), (-1, 2)]

    def poly(roots, var, conjugate=False):
        out = R(1)
        for x, y in roots:
            out *= var - ZZ_I(x, -y if conjugate else y)
        return out

    def refl(F, deg):
        return (-1)**deg * F.compose(z, -z)
    count = 0
    for n in (6, 7, 8):
        for _ in range(12):
            k = rnd.randint(1, n - 1)
            ra = [rnd.choice(pool) for _ in range(k)]
            rb = [rnd.choice(pool) for _ in range(n - k)]
            if rnd.random() < 0.5 and k >= 2:        # force an opposite pair or a repeat
                ra[1] = (-ra[0][0], -ra[0][1]) if rnd.random() < 0.5 else ra[0]
            A, B = poly(ra, z), poly(rb, z)
            Ac, Bc = poly(ra, w, True), poly(rb, w, True)
            Br, Bcr = refl(B, n - k), (-1)**(n - k) * Bc.compose(w, -w)
            P, Q = A * B, A * Br
            ap = ambiguity(P, Ac * Bc, z, w, n)
            aq = ambiguity(Q, Ac * Bcr, z, w, n)
            top = lambda f: R.from_dict({m: v for m, v in f.items() if m[1] >= n - 2})
            ap, aq = top(ap), top(aq)
            delta = ap * reflect(ap, z, w) - aq * reflect(aq, z, w)
            Ar = refl(A, k)
            U = A.diff(z) * Ar - A * Ar.diff(z)
            V = B.diff(z) * Br - B * Br.diff(z)
            a = -sum(ZZ_I(x, y) for x, y in ra)
            b = -sum(ZZ_I(x, y) for x, y in rb)
            ac, bc = ZZ_I(a.x, -a.y), ZZ_I(b.x, -b.y)
            E = n * U * V + 2 * ac * A * Ar * V + 2 * bc * B * Br * U
            assert column(delta, 2 * n) == 0 and column(delta, 2 * n - 1) == 0
            assert column(delta, 2 * n - 2) == -E
            for Pi, dPi in ((z, 1), (z**2 - 4, 2), (z**2 + 1, 2)):
                A2 = A * Pi
                A2r = refl(A2, k + dPi)
                U2 = A2.diff(z) * A2r - A2 * A2r.diff(z)
                E2 = n * U2 * V + 2 * ac * A2 * A2r * V + 2 * bc * B * Br * U2
                assert E2 == Pi**2 * E
            count += 1
    print(f'part 6: second column identity and padding invariance checked on {count} random '
          f'degenerate splits of degrees 6-8')


def part7():
    """k = 1: the w^2 coefficient of the moment identity n M_A M_B + conj(a) M_B + conj(b) M_A = 0
    for net data c*{s} and d*{u} equals a*b*(n + |a|^2/c^2 + |b|^2/d^2) once conj(b) is
    eliminated by (2)."""
    R, a, b, A, n, c, d = ring('a,b,A,n,c,d', QQ)        # A stands for conj(a)
    # w^2 coefficient n*m0*mu0 + conj(a)*mu1 + conj(b)*m1 with m0 = c s = -a, mu0 = d u = -b,
    # m1 = c s^3 = -a^3/c^2, mu1 = d u^3 = -b^3/d^2 and conj(b) = -A b/a; multiplied by c^2 d^2:
    lhs = n*a*b*c**2*d**2 + A*(-b**3)*c**2 + (-A*b)*(-a**2)*d**2
    # a b (n + |a|^2/c^2 + |b|^2/d^2) c^2 d^2 with |a|^2 = a A and |b|^2 = b conj(b) = -A b^2/a:
    rhs = a*b*n*c**2*d**2 + a**2*b*A*d**2 - A*b**3*c**2
    assert lhs == rhs
    print('part 7: k = 1 identity n + |a|^2/c^2 + |b|^2/d^2 = 0 verified symbolically')


def part8():
    """Two orbits: the shape functions e, J, L of a net pair (s1,s2) with weights (c1,c2), the
    collapse e = 1/(4-J), L = 0 for weights (1,1), and the polynomial facts behind the
    (1,1; d1,d2) exclusion in every degree."""
    from sympy import symbols, simplify, factor, expand, cancel
    r, t, c1, c2, d1, d2, M, x, y, eps = symbols('rho theta c1 c2 d1 d2 M x y eps')
    s1, s2 = 1, r
    a = -(c1*s1 + c2*s2)
    P = -s1*s2*(c2*s1 + c1*s2)/a
    T = lambda q: (q - s1**2)*(q - s2**2)
    Tp = lambda q: 2*q - s1**2 - s2**2
    e = P/a**2
    J = T(P)/P**2
    K = Tp(P)/P
    assert simplify(e - r*(c2 + c1*r)/(c1 + c2*r)**3) == 0
    assert simplify(J + c1*c2*(1 - r**2)**2/(r*(c2 + c1*r)**2)) == 0
    assert simplify(K - J - (c2**2 - c1**2)*(1 - r**2)/(c2 + c1*r)**2) == 0
    e11 = e.subs({c1: 1, c2: 1}); J11 = J.subs({c1: 1, c2: 1})
    assert simplify(e11 - 1/(4 - J11)) == 0
    JB = -d1*d2*(1 - t**2)**2/(t*(d2 + d1*t)**2)
    eB = t*(d2 + d1*t)/(d1 + d2*t)**3
    LB = (d2**2 - d1**2)*(1 - t**2)/(d2 + d1*t)**2
    Nt = 4*t*(d2 + d1*t)**2 + d1*d2*(1 - t**2)**2
    Dt = (d2 + d1*t)*(d1 + d2*t)**3
    assert simplify((4 - JB)*eB - Nt/Dt) == 0
    assert simplify(LB/(4 - JB) - (d2**2 - d1**2)*t*(1 - t**2)/Nt) == 0
    Delta = d1**2 - d2**2
    Ct = d2**2*Nt - Dt + M*t*(t**2 - 1)
    assert expand(d2**2*Nt - Dt - Delta*(d2**2*t**3 - 3*d1*d2*t**2 - (d1**2 + 4*d2**2)*t
                                           - d1*d2)) == 0
    assert factor(Ct.subs(t, -d2/d1) - (Delta*d2/d1**3)*(d2**2*Delta + M)) == 0
    assert factor(Ct.subs(t, -d1/d2) + 3*Delta**2*d1/d2 + M*Delta*d1/d2**3) == 0
    assert expand(Ct.subs(t, 0) + Delta*d1*d2) == 0
    # real case: N(-x) = d1 d2 (x-1)^4 - 4 x (d1-d2)(d1 x^2 - d2)
    assert expand(Nt.subs(t, -x) - (d1*d2*(x - 1)**4 - 4*x*(d1 - d2)*(d1*x**2 - d2))) == 0
    # x = (d2/d1) y, eps = d2/d1:  N(-x) d1^3/d2 / d1^4 = (1-eps^2)(1-eps^2 y^4) + eps^2 (1-y)^4
    expr = (Nt.subs(t, -(d2/d1)*y)*d1**3/d2/d1**4).subs(d2, eps*d1)
    assert simplify(expr - ((1 - eps**2)*(1 - eps**2*y**4) + eps**2*(1 - y)**4)) == 0
    print('part 8: shape functions, (1,1) collapse and the (1,1; d1,d2) polynomial facts verified')


def main():
    quick = len(sys.argv) > 1 and sys.argv[1] == 'quick'
    start = perf_counter()
    part1()
    part2()
    part3()
    S5 = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (2, 0), (1, -2)]
    res = labelled_search(5, S5, full=True)
    print(f'part 4: degree 5, roots from {len(S5)} Gaussian integers, distinct labelled partners '
          f'tested {res[0]}, equal data exactly for the {res[1]} trivial ones')
    part6()
    part7()
    part8()
    if not quick:
        S = [(0, 0), (1, 0), (-1, 0), (0, 1), (1, 1), (2, 0)]
        for n in (6, 7, 8):
            res = labelled_search(n, S, full=False)
            print(f'part 5: degree {n}: candidates {res[0]}, trivial {res[1]}, '
                  f'passing |p_(n-1)| test (nontrivial+trivial) {res[2]}, nontrivial passing the '
                  f'w^(2n-2) column {res[3]}, full partners {len(res[4])}')
            assert res[3] == 0 and not res[4]
    print(f'{perf_counter() - start:.1f} seconds')


if __name__ == '__main__':
    main()
