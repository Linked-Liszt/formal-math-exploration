"""Exact regression and symbolic identities. SymPy 1.14, typical memory <150 MB."""
from itertools import combinations_with_replacement, product
from math import factorial
from time import perf_counter

from sympy import ZZ, ZZ_I
from sympy.polys.rings import ring


def reflect(poly, z, w):
    return poly.compose([(z, -z), (w, -w)])


def ambiguity(p, star_p, z, w, n):
    total = p * star_p
    for k in range(1, n + 1):
        p, star_p = p.diff(z), star_p.diff(w)
        total += (p * star_p).quo_ground(factorial(k))
    return total


def column(poly, j):
    return poly.ring.from_dict({(i, 0, *tail): value
                                for (i, k, *tail), value in poly.items() if k == j})


def symbolic(left, right):
    n = left + right
    names = ['z', 'w']
    for prefix, size in [('a', left), ('b', right), ('A', left), ('B', right)]:
        names.extend(f'{prefix}{i}' for i in range(1, size + 1))
    R, z, w, *coeffs = ring(','.join(names), ZZ)
    a, b, ac, bc = coeffs[0], coeffs[left], coeffs[n], coeffs[n+left]

    def factor(x, offset, degree):
        return x**degree + sum(coeffs[offset+i]*x**(degree-1-i) for i in range(degree))

    F, G = factor(z, 0, left), factor(z, left, right)
    Fc, Gc = factor(w, n, left), factor(w, n+left, right)
    Fr, Gr = (-1)**left * F.compose(z, -z), (-1)**right * G.compose(z, -z)
    Gcr = (-1)**right * Gc.compose(w, -w)
    p, q = F*G, F*Gr
    ap = ambiguity(p, Fc*Gc, z, w, n)
    aq = ambiguity(q, Fc*Gcr, z, w, n)
    if n == 4:
        # Independently match every w-column of the Horner form in Check.lean.
        for f, fs, direct in ((p,Fc*Gc,ap),(q,Fc*Gcr,aq)):
            k3, k2, k1, k0 = [column(fs,i) for i in (3,2,1,0)]
            f1 = f.diff(z)
            f2 = f1.diff(z)
            f3 = f2.diff(z)
            collected = (k0*f+k1*f1+k2*f2+k3*f3+f3.diff(z)
                         + w*(k1*f+2*k2*f1+3*k3*f2+4*f3
                              + w*(k2*f+3*k3*f1+6*f2+w*(k3*f+4*f1+w*f))))
            assert direct == collected
    # Keep only the three high w-columns before multiplication.
    def top(poly):
        return R.from_dict({k: v for k, v in poly.items() if k[1] >= n-2})
    ap, aq = top(ap), top(aq)
    delta = ap*reflect(ap, z, w) - aq*reflect(aq, z, w)
    U = F.diff(z)*Fr - F*Fr.diff(z)
    V = G.diff(z)*Gr - G*Gr.diff(z)
    E = n*U*V + 2*ac*F*Fr*V + 2*bc*G*Gr*U
    assert column(delta, 2*n) == column(delta, 2*n-1) == 0
    assert column(delta, 2*n-2) == -E
    assert R.from_dict({(0,*k[1:]): v for k,v in E.items() if k[0] == 2*n-2}) == -4*(a*bc+b*ac)
    if left == right == 2:
        c, d = coeffs[1], coeffs[3]
        t = z*z
        H = lambda x, y: (t+y)**2-x*x*t
        assert E == 4*(n*a*b*(t-c)*(t-d) - ac*b*(t-d)*H(a,c)
                       - bc*a*(t-c)*H(b,d))
    if left == 1:
        assert E == 2*((ac*(z*z-a*a)-n*a)*V - 2*a*bc*G*Gr)


def finite():
    _, z, w = ring('z,w', ZZ_I)
    roots = [(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1)]
    cases = partners = 0
    cache = {}

    def signature(ks):
        key = tuple(sorted(ks))
        if key not in cache:
            p, ps = z**0, w**0
            for x,y in key:
                p *= z-ZZ_I(x,y)
                ps *= w-ZZ_I(x,-y)
            ap = ambiguity(p, ps, z, w, len(key))
            cache[key] = ap*reflect(ap, z, w)
        return cache[key]

    for n in range(1,5):
        for rs in combinations_with_replacement(roots,n):
            for signs in product((1,-1), repeat=n):
                qs = tuple((s*x,s*y) for s,(x,y) in zip(signs,rs))
                same = signature(rs) == signature(qs)
                trivial = sorted(qs) in [sorted(rs),sorted((-x,-y) for x,y in rs)]
                assert same == trivial
                partners += same
                cases += 1
    return cases, partners


if __name__ == '__main__':
    start = perf_counter()
    for n in range(2,5):
        for left in range(1, n//2+1):
            symbolic(left, n-left)
    print('All four symbolic splits verified.')
    print('Labeled sign masks, trivial matches:', finite())
    print(f'{perf_counter()-start:.2f} seconds')
