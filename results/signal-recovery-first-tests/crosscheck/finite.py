"""Independent exact small tests; run with Python 3 and SymPy."""
from collections import Counter
from itertools import combinations, product
from math import isqrt, lcm
from random import Random
import sympy as sp
from sympy.polys.matrices import DomainMatrix


def pieri(k):
    n = k*k
    states = {(0,)*k: 1}
    for _ in range(n):
        counts = Counter()
        for shape, ways in states.items():
            for rows in combinations(range(k), k-1):
                new = tuple(a + (i in rows) for i,a in enumerate(shape))
                if n-k >= new[0] and all(a >= b for a,b in zip(new,new[1:])):
                    counts[new] += ways
        states = counts
    return states[(n-k,)*k]


def combs(k, n):
    x = sp.Symbol('x')
    order = lcm(4*k,n)
    modulus = sp.cyclotomic_poly(order,x)
    def sample(offset, j):
        exponents = [m*(j*(order//n) - (4*h+offset)*(order//(4*k)))
                     for h in range(k) for m in range(-k,k+1)]
        return sp.rem(sum(x**(e % order) for e in exponents),modulus,x)
    data = [[sample(offset,j) for j in range(n)] for offset in (-1,1)]
    if n == 2*k:
        assert data == [[k]*n]*2
    else:
        assert data[0][1] != data[1][1]


def phase():
    basis = []
    for i in range(3):
        basis.append(sp.eye(3)[:,i]*sp.eye(3)[i,:])
    for i,j in combinations(range(3),2):
        for a in (1,sp.I):
            h = sp.zeros(3)
            h[i,j], h[j,i] = a, sp.conjugate(a)
            basis.append(h)
    alphabet = [a+sp.I*b for a,b in product(range(-1,2),repeat=2)]
    def lifting_row(row):
        a = sp.Matrix([row])
        return [(a*h*a.H)[0].expand() for h in basis]
    # Rows recur across seeds.
    from functools import cache
    lift = cache(lifting_row)
    passed = []
    for seed in range(128):
        rng = Random(seed)
        a = sp.Matrix([lift(tuple(rng.choice(alphabet) for _ in range(3)))
                       for _ in range(8)])
        vectors = a.nullspace()
        if len(vectors) != 1:
            continue
        h = sum((c*b for c,b in zip(vectors[0],basis)),sp.zeros(3))
        if h.det() != 0:
            passed.append(seed)
            if seed == 38:
                assert h.det() == 12
    assert len(passed)==78 and 38 in passed


def blind():
    pairs = list(combinations(range(3),2))
    # A fresh dictionary and unequal gains. All bipartitions up to band relabeling.
    a = sp.Matrix([[3,8,-4],[-7,2,5],[9,5,1],[4,-3,7]])
    for n in (3,4):
        for mask in range(1,2**(n-1)):
            band = [int(mask >> j & 1) for j in range(n)]
            for (i,j) in pairs:
                z = [(2*a[t,i]-3*a[t,j])*(5 if band[t] else -2) for t in range(n)]
                assert all(z)
                valid = []
                for u,v in pairs:
                    # Linear in both signal coefficients and *inverse* band gains.
                    m = sp.Matrix([[a[t,u],a[t,v], -z[t]*(1-band[t]), -z[t]*band[t]]
                                   for t in range(n)])
                    basis = m.nullspace()
                    if basis:
                        assert len(basis)==1 and all(basis[0])
                        valid.append((u,v))
                assert valid == (pairs if n==3 else [(i,j)])


def circulant():
    field = sp.GF(1009)
    rng = Random(234795)
    for n in range(2,11):
        for ell in range(1,n):
            k = isqrt(n*(n-ell))
            left,right = [[[rng.randrange(1009) for _ in range(k)] for _ in range(n)]
                           for _ in range(2)]
            rows = [[u*v for u in left[i] for v in right[(i+shift)%n]]
                    for i in range(n) for shift in range(n-ell)]
            a = DomainMatrix.from_list(rows,field)
            assert a.rank()==k*k, (n,ell)
            if (n,ell)==(9,5):
                print('G(9,5) complementary determinant',int(a.det())%1009,'mod 1009')


if __name__ == '__main__':
    assert [pieri(k) for k in (2,3)] == [2,42]
    for k in (1,2,3):
        for n in (2*k,2*k+1):
            combs(k,n)
    phase()
    blind()
    circulant()
    print('Passed Pieri, cyclotomic, 78/128 frames, all support/band splits and 45 patterns.')
