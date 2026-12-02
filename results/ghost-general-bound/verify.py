"""Exact certificates for the quadratic ghost bound's finite corollaries.

Python standard library, one process. Typical memory well below 1 GB.
Run without -O, from any directory. No files or network access required.
"""
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, isqrt, lcm
from random import Random


def multiply(left, right):
    """Ordinary homogeneous coefficients, in increasing U-exponent."""
    out = [0] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            out[i + j] += x * y
    return tuple(out)


def form(directions, quotient=(1,)):
    result = quotient
    for a, b in directions:
        result = multiply(result, (b, a))
    return result


@lru_cache(None)
def weights(k):
    binomials = [comb(k, j) for j in range(k + 1)]
    common = lcm(*binomials)
    return tuple(common // x for x in binomials)


def hankel(coeff, d):
    h = [x * y for x, y in zip(coeff, weights(len(coeff) - 1))]
    return [h[i:i+d+1] for i in range(len(h) - d)]


def exact_rank(matrix):
    """Integer row elimination with content removal."""
    rows = [row.copy() for row in matrix]
    count = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(count, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[count], rows[pivot] = rows[pivot], rows[count]
        base = rows[count]
        for i in range(count + 1, len(rows)):
            v = rows[i]
            if v[j]:
                row = [base[j]*x - v[j]*y for x, y in zip(v, base)]
                g = gcd(*row)
                rows[i] = [x // g for x in row] if g else row
        count += 1
        if count == len(rows):
            break
    return count


def modular_rank_bound(matrix, p, level):
    """Every rational lift of this integral matrix has at least this rank."""
    modulus = p**level
    rows = [[x % modulus for x in row] for row in matrix]
    pivots = 0
    while modulus > 1 and rows and rows[0]:
        unit = next(((i, j) for i, row in enumerate(rows)
                     for j, x in enumerate(row) if x % p), None)
        if unit is None:
            rows = [[x // p for x in row] for row in rows]
            modulus //= p
            continue
        i, j = unit
        base = rows.pop(i)
        inv = pow(base[j], -1, modulus)
        rows = [[(x - row[j]*inv*base[t]) % modulus
                 for t, x in enumerate(row) if t != j] for row in rows]
        pivots += 1
    return pivots


def v2(x):
    if not x:
        raise ValueError("valuation of zero needs an explicit precision bound")
    return (x & -x).bit_length() - 1


def profiles2(m):
    return [parts[::-1] for parts in combinations_with_replacement(range(m//2 + 1), 3)
            if sum(parts) == m]


def bit_polynomial_product(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
    return out


def linear_solutions(equations, n):
    """Packed GF(2) rows. Bit n is the right hand side."""
    mask = (1 << n) - 1
    pivots = {}
    for row in equations:
        while row & mask:
            bit = row & -row
            if bit not in pivots:
                pivots[bit] = row
                break
            row ^= pivots[bit]
        else:
            if row:  # 0 = 1
                return []
    ordered = sorted(pivots.items(), reverse=True)

    def complete(x):
        for bit, row in ordered:
            if (x & row).bit_count() % 2:
                x |= bit
        return x & mask

    solutions = [complete(1 << n)]
    for j in range(n):
        if 1 << j not in pivots:
            change = complete(1 << j)
            solutions += [x ^ change for x in solutions]
    return solutions


@lru_cache(None)
def chart_constraints(k, counts):
    """(offset to content exponent, sparse linear form, binary coefficient mask).
    None as exponent imposes exact zero.
    """
    out = []
    for mode, count in enumerate(counts):
        if count == 0:
            continue
        for j in range(k + 1):
            if mode == 0:
                terms = ((j, 1),)
            elif mode == 1:
                terms = ((k-j, 1),)
            else:
                terms = tuple((i, (-1)**(i-j) * comb(k-j, i-j))
                              for i in range(j, k + 1))
            bits = sum((x & 1) << i for i, x in terms)
            exponent = None if j == 0 else max(count-j, 0) - v2(comb(k, j))
            out.append((exponent, terms, bits))
    return out


def bit_tuple(x, n):
    return tuple((x >> j) & 1 for j in range(n))


def rule_out_pairs(k, d, counts, content=None, raw=None, levels=5, budget=4000):
    """True ONLY for an empty exhaustive residue search. A budget exit is inconclusive."""
    vals = [v2(comb(k, i)) for i in range(k + 1)]
    extra = []
    if content is not None:
        for i, val in enumerate(vals):
            required = (raw >> i) & 1
            if val > content:
                if required:
                    return True
            else:
                bit = content - val
                extra.append((bit+1, ((i, 1),), 1 << i, required << bit))

    def constraints(b, precision):
        result = [(precision if offset is None else b+offset, terms, mask, 0)
                  for offset, terms, mask in chart_constraints(k, counts)
                  if offset is None or b+offset > 0]
        return result + extra

    hsize = k+1
    dimension = hsize+d+1
    cmask = (1 << (d+1))-1
    congruences = constraints(content or 0, 1)
    rows = [bits | ((target & 1) << hsize) for _, _, bits, target in congruences]
    pairs = []
    for cm in range(1, 1 << (d+1)):
        for hm in linear_solutions(rows + [cm << i for i in range(k-d+1)], hsize):
            if hm:
                pairs.append((bit_tuple(hm, hsize), bit_tuple(cm, d+1), hm, cm))
    for ell in range(1, levels):
        if not pairs:
            return True
        if len(pairs) > budget:
            return False
        new_pairs = []
        for h, c, hm, cm in pairs:
            b = content
            if b is None:
                b = min(val + (v2(x) if x else ell) for x, val in zip(h, vals))
            # The first odd entry in each vector is scaled to exactly one.
            eq = [hm & -hm, (cm & -cm) << hsize]
            inconsistent = False
            for power, terms, bits, target in constraints(b, ell+1):
                residue = sum(t*h[i] for i, t in terms) - target
                if residue % (1 << min(power, ell)):
                    inconsistent = True
                    break
                if power > ell:
                    eq.append(bits | (((residue >> ell) & 1) << dimension))
            if inconsistent:
                continue
            for i in range(k-d+1):
                value = sum(x*y for x, y in zip(c, h[i:]))
                linear = (cm << i) | (((hm >> i) & cmask) << hsize)
                eq.append(linear | (((value >> ell) & 1) << dimension))
            for change in linear_solutions(eq, dimension):
                hv = tuple(x + (((change >> i) & 1) << ell) for i, x in enumerate(h))
                cv = tuple(x + (((change >> (hsize+i)) & 1) << ell) for i, x in enumerate(c))
                new_pairs.append((hv, cv, hm, cm))
                if len(new_pairs) > budget:
                    return False
        pairs = new_pairs
    return not pairs


def binary_certificate(k, d, counts):
    if rule_out_pairs(k, d, counts, budget=4000):
        return True
    q = k-sum(counts)
    if q > 5:
        return False
    a, _, c = counts
    factor = 1 << a
    for _ in range(c):
        factor ^= factor << 1
    max_content = max(v2(comb(k, i)) for i in range(k+1))
    for quotient in range(1, 1 << (q+1)):
        raw = bit_polynomial_product(factor, quotient)
        for content in range(max_content+1):
            if not rule_out_pairs(k, d, counts, content, raw):
                return False
    return True


@lru_cache(None)
def local_class(count, r, prime, modulus, fixed_first):
    # r = prime denotes V. Other classes have factors U + t V, t = r modulo prime.
    pool = {(1,)}
    for j in range(count):
        if r == prime:
            factors = [(1, t) for t in range(0, modulus, prime)]
        else:
            factors = [(t, 1) for t in range(r, modulus, prime)]
        if j == 0 and fixed_first:
            factors = factors[:1]
        pool = {tuple(x % modulus for x in multiply(poly, fac))
                for poly in pool for fac in factors}
    return sorted(pool)


def split_dyadic_certificate(k, d, counts):
    """Refine normalized class products; each rejected parent includes every lift."""
    precision = {(18,(6,6,6)): 5, (19,(9,6,4)): 4, (19,(9,5,5)): 4}.get((k,counts))
    if sum(counts) != k or precision is None:
        return False
    parents = [tuple((0,)*(c+1) for c in counts)]
    for level in range(1,precision+1):
        modulus = 1 << level
        descendants = []
        for count, residue in zip(counts,(0,2,1)):
            groups = {}
            for poly in local_class(count, residue, 2, modulus, True):
                parent = tuple(x % (modulus//2) for x in poly)
                groups.setdefault(parent, []).append(poly)
            descendants.append(groups)
        next_parents = []
        for old in parents:
            pools = [table[part] for table,part in zip(descendants,old)]
            for child in product(*pools):
                coeff = multiply(multiply(child[0],child[1]),child[2])
                if modular_rank_bound(hankel(coeff,d),2,level) <= d:
                    next_parents.append(child)
        parents = next_parents
        if not parents:
            return True
    return False


def ternary_certificate(m, k, d):
    q = k-m
    if q > 4:
        return False
    for asc in combinations_with_replacement(range(m//2+1), 4):
        if sum(asc) != m:
            continue
        for level in (1, 2):
            modulus = 3**level
            classes = [local_class(num, r, 3, modulus, i < 3)
                       for i, (r, num) in enumerate(zip((0, 1, 3, 2), asc[::-1]))]
            estimate = modulus**q
            for group in classes:
                estimate *= len(group)
            if estimate > 30000:
                return False
            quotients = [v for i in range(q+1) for v in product(
                *([range(0,modulus,3)]*i + [(1,)] + [range(modulus)]*(q-i)))]
            passed = True
            for factors in product(*classes):
                poly = (1,)
                for fac in factors:
                    poly = multiply(poly, fac)
                if any(modular_rank_bound(hankel(multiply(poly, v), d), 3, level) <= d
                       for v in quotients):
                    passed = False
                    break
            if passed:
                break
        else:
            return False
    return True


LOWER = {7: 10, 8: 12, 9: 15, 10: 18, 11: 21, 12: 24, 13: 28, 14: 30,
         15: 36, 16: 36, 17: 42, 18: 48, 19: 54, 20: 56}


@lru_cache(None)
def certify_rank(m, k, d):
    if all(binary_certificate(k, d, p) or split_dyadic_certificate(k, d, p)
           for p in profiles2(m)):
        return 2
    if ternary_certificate(m, k, d):
        return 3
    return None


def finite_lower_bounds():
    for m, target in LOWER.items():
        log = []
        for k in range(m, 2*(target-1)//3+2):
            required = next(r for r in range(3, k//2+2) if r*(k+2-r) > 2*(target-1))
            if required == 3:
                continue  # Lemma 9 covers this and the entire omitted tail.
            factors = k if k == m+1 else m
            prime = certify_rank(factors, k, required-1)
            assert prime is not None, (m, k, required)
            log.append(f"{k}/{required}/{prime}")
        print(f"m={m:2d}, lower={target:2d}, degree/rank/prime " + " ".join(log), flush=True)




BASE = [(1,0), (0,1), (1,1), (1,-1)]
EARLY = BASE + [(2,1), (1,2), (2,-1), (3,1), (1,-3), (4,3), (3,2)]
MID = BASE + [(2,1), (1,2), (2,-1), (1,-3), (1,-2)]
SIXTEEN = [(0,1), (1,-3), (1,-2), (1,-1), (1,0), (1,1), (1,2), (1,4),
           (2,-1), (2,1), (3,-2), (4,-5), (5,-8), (5,-1), (5,6), (10,-9)]
SEVENTEEN = [(0,1), (1,-4), (1,-3), (1,-2), (1,-1), (1,0), (1,1), (1,2),
             (1,3), (2,-5), (2,-1), (2,1), (3,-5), (3,1), (3,2), (4,3), (5,1)]
EIGHTEEN = [(0,1), (1,-10), (1,-3), (1,-2), (1,-1), (1,0), (1,1), (1,2),
            (1,4), (1,11), (2,-1), (2,1), (3,-2), (3,5), (4,-5), (4,9), (5,-1), (5,6)]
NINETEEN = [(0,1), (1,-3), (1,-2), (1,-1), (1,0), (1,1), (1,2), (1,4), (1,11),
            (2,-1), (2,1), (3,-16), (3,-2), (3,5), (4,-5), (5,-1), (5,6), (6,17), (9,1)]
WITNESSES = [EARLY[:m] for m in range(1,12)] + [
    MID + [(2,-3), (3,-2), (3,-1)],
    MID + [(1,4), (3,-2), (4,-5), (5,-1)],
    MID + [(1,-4), (1,3), (2,-3), (3,-2), (3,-1)],
    MID + [(3,2), (1,-4), (1,3), (3,1), (4,3), (5,1)],
    SIXTEEN, SEVENTEEN, EIGHTEEN, NINETEEN, NINETEEN + [(13,-4)]]
UPPER = [1,2,3,4,6,6,10,12,18,20,30,30,42,58,86,116,146,220,304,388]


def stencil(directions):
    signed = {(0,0): 1}
    for a, b in directions:
        updated = Counter(signed)
        for (x, y), sign in signed.items():
            updated[x+a,y+b] -= sign
        signed = {site: sign for site, sign in updated.items() if sign}
    return signed


def check_lines(signed, directions, n):
    assert set(signed.values()) == {-1, 1}
    f = [z for z, s in signed.items() if s == 1]
    g = [z for z, s in signed.items() if s == -1]
    assert len(f) == len(g) == n and set(f).isdisjoint(g)
    assert all((a,b) != (0,0) for a,b in directions)
    assert all(a*d != b*c for (a,b),(c,d) in combinations(directions,2))
    for a, b in directions:
        assert Counter(a*y-b*x for x,y in f) == Counter(a*y-b*x for x,y in g)


def moment(signed, k):
    return [comb(k,i)*sum(s*x**i*y**(k-i) for (x,y),s in signed.items()) for i in range(k+1)]


def check_witnesses():
    from math import factorial
    central = []
    for m, (directions, n) in enumerate(zip(WITNESSES, UPPER), 1):
        assert m == len(directions)
        signed = stencil(directions)
        check_lines(signed, directions, n)
        for j in range(m):
            assert not any(moment(signed, j))
        poly = form(directions)
        assert moment(signed, m) == [(-1)**m*factorial(m)*x for x in poly]
        ranks = [exact_rank(hankel(poly, j)) for j in range(m+1)]
        r = ranks[m//2]
        central.append(r)
        assert ranks == [min(j+1,m-j+1,r) for j in range(m+1)]
        assert sum(ranks) == r*(m+2-r) <= 2*n
        if m <= 10:
            previous = 0
            for d in range(m+1):
                evaluation = [[x**i*y**(j-i) for j in range(d+1) for i in range(j+1)]
                              for x,y in signed]
                dimension = exact_rank(evaluation)
                assert dimension-previous >= ranks[d]
                previous = dimension
    assert central[5:10] == [2,4,4,5,6]
    published_small = [1, 2, 3, 4, 6, 6]
    assert UPPER[:6] == published_small
    for m, n in enumerate(UPPER, 1):
        finite_lower = published_small[m-1] if m <= 6 else LOWER[m]
        assert finite_lower <= n
        if m >= 2:
            u = max(0, (m+2)//3 - 2*((m*m).bit_length()-1))
            assert (u+1)*(m+1-u) <= 2*n
    # A binary example whose first nonzero moment has a nonsplit quadratic quotient.
    directions = WITNESSES[6]
    f = stencil(directions)
    second = {(r*x,r*y): s for r,s in ((1,-1),(2,1)) for x,y in ((0,1),(1,0),(-1,0),(0,-1))}
    conv = {(x+100*u,y+100*v): s*t for (x,y),s in f.items() for (u,v),t in second.items()}
    assert len(conv) == len(f)*len(second)
    check_lines(conv, directions, len(conv)//2)
    assert all(not any(moment(conv,j)) for j in range(9))
    expected = form(directions,(1,0,1))
    assert moment(conv,9) == [-3*100**2*factorial(9)*x for x in expected]
    print("Binary witnesses (m=1..20):", UPPER)
    print("Middle ranks of their first moments:", central)
    print("Seven measured directions with first moment in degree nine: passed")


def vanishing_basis(sites, degree):
    """Rational nullspace of point evaluation in the monomial basis."""
    exponents = [(i, j-i) for j in range(degree+1) for i in range(j+1)]
    matrix = [[Fraction(x**a*y**b) for a,b in exponents] for x,y in sites]
    width = len(exponents)
    pivots = []
    for j in range(width):
        row = len(pivots)
        pivot = next((i for i in range(row, len(matrix)) if matrix[i][j]), None)
        if pivot is None:
            continue
        matrix[row], matrix[pivot] = matrix[pivot], matrix[row]
        scale = matrix[row][j]
        matrix[row] = [v / scale for v in matrix[row]]
        for i, other in enumerate(matrix):
            if i != row and other[j]:
                matrix[i] = [a - other[j]*b for a,b in zip(other, matrix[row])]
        pivots.append(j)
    for j in range(width):
        if j not in pivots:
            coeff = [Fraction(0)]*width
            coeff[j] = Fraction(1)
            for i, column in enumerate(pivots):
                coeff[column] = -matrix[i][j]
            yield {exp: val for exp,val in zip(exponents, coeff) if val}


def gradient(poly, x, y):
    dx = sum(a*c*x**(a-1)*y**b for (a,b),c in poly.items() if a)
    dy = sum(b*c*x**a*y**(b-1) for (a,b),c in poly.items() if b)
    return dx, dy


def check_equality_cases():
    for m, r, s in ((6,2,6), (7,4,5), (8,4,6)):
        sites = stencil(WITNESSES[m-1])
        assert len(sites) == r*s
        first = next(vanishing_basis(sites, r))
        dx = {z: gradient(first, *z) for z in sites}
        for second in vanishing_basis(sites, s):
            values = set()
            for z, sign in sites.items():
                ax, ay = dx[z]
                bx, by = gradient(second, *z)
                values.add(sign * (ax*by - ay*bx))
            if len(values) == 1 and 0 not in values:
                break
        else:
            raise AssertionError(("constant signed Jacobian", m))
    # Endpoint exclusions beyond those needed for the tabulated lower bounds.
    for factors, degree, operator in ((9,11,3), (11,11,4), (10,13,3)):
        assert certify_rank(factors, degree, operator) == 2
    print("Endpoint rank certificates and signed Jacobians at m=6,7,8: passed")


def primitive(a,b):
    g = gcd(a,b)
    if a < 0 or (a == 0 and b < 0):
        g = -g
    return a//g,b//g


def six_orbits(count):
    chosen = set()
    seed = 0
    while len(chosen) < 6*count:
        u,v = 1,seed
        orbit = set()
        for _ in range(6):
            orbit.add(primitive(u,v))
            u,v = -3*v,u+3*v
        assert len(orbit) == 6
        if not (chosen & orbit):
            chosen.update(orbit)
        seed += 1
    return sorted(chosen)


def negative_controls():
    for k in (6,7,8,18,31):
        harmonic = [comb(k,i)*(1,0,-1,0)[i%4] for i in range(k+1)]
        assert exact_rank(hankel(harmonic, k//2)) == 2
    orbit_ranks = []
    for m in (6,18,30,42,54):
        r = exact_rank(hankel(form(six_orbits(m//6)), m//2))
        assert r <= m//2-1
        orbit_ranks.append(r)
    # Neither completed sieve may certify either false statement.
    for m, d in ((6,2),(8,4)):
        assert exact_rank(hankel(form(WITNESSES[m-1]), d)) < d+1
        assert certify_rank(m,m,d) is None
    print("Rational six-orbit controls (degrees 6,18,30,42,54):", orbit_ranks)


def balanced(directions, p):
    ds = [primitive(a,b) for a,b in directions]
    while True:
        counts = Counter((b*pow(a,-1,p))%p if a%p else None for a,b in ds)
        residue, amax = counts.most_common(1)[0]
        # Move the largest class to U mod p.
        ds = ([(b,a) for a,b in ds] if residue is None
              else [(a,b-residue*a) for a,b in ds])
        if 2*amax <= len(ds):
            return ds, amax
        # Divide that heavy class by p after scaling its first coordinate.
        ds = [primitive(p*a,b) for a,b in ds]


def valuation(x,p):
    if not x:
        raise ValueError("zero coefficient")
    if p == 2:
        return v2(x)
    val = 0
    while x%p == 0:
        x //= p
        val += 1
    return val


def stress():
    rng = Random(310831)
    pool = [(a,b) for a in range(1,15) for b in range(-17,18) if gcd(a,b)==1]
    quotients = [(1,), (0,1), (1,0,1), (3,0,1), (0,0,1), (0,2,-3,4), (1,0,0,-6,2,0,1)]
    cases = 0
    window_margins = []
    for m in (6,7,8,9,10,11,12,15,18,24,31,45,63,80,96):
        sets = [rng.sample(pool, m) for _ in range(24)]
        sets += [[(1,j) for j in range(m)], [(1,2**j) for j in range(m)],
                 [(3**j,2**j) for j in range(m)]]
        # Three separated residue classes, internally close to high precision.
        cluster = [(1,2**12*(j+1)) if j%3==0 else
                   (2**12*(j+1),1) if j%3==1 else (1,1+2**12*(j+1))
                   for j in range(m)]
        sets += [cluster,cluster,cluster]
        for j, directions in enumerate(sets):
            if j == len(sets)-3:
                q = (1,)+(0,)*17
            elif j == len(sets)-2:
                q = (0,)*21+(1,)
            elif j == len(sets)-1:
                q = (2**30,-1,0,0,1,0,2**24)
            else:
                q = quotients[j%len(quotients)]
            k = m+len(q)-1
            for p in (2,3):
                ds,a = balanced(directions,p)
                assert (m+p)//(p+1) <= a <= m//2
                poly = form(ds,q)
                h = [x*z for x,z in zip(poly,weights(k))]
                binval = [valuation(comb(k,i),p) for i in range(k+1)]
                w = max(binval)
                wstar = min(binval[a:a+len(q)])
                smallest_class_bound = (m+p)//(p+1)
                disc = (m-2*smallest_class_bound)**2 + 4*w*w
                min_rank = 1 + max(0,(m-2*w-isqrt(disc)+1)//2)
                for num,den in ((1,2),(1,3),(2,3)):
                    J = min((den*valuation(x,p)+num*i,i) for i,x in enumerate(h) if x)[1]
                    assert (den-num)*(J-a) >= -den*w
                    assert num*(k-J-(m-a)) >= -den*w
                    cost = (den-num)*max(0,a-J) + num*max(0,J-a-len(q)+1)
                    assert cost <= den*(binval[J]-wstar)
                    min_rank = max(min_rank,1+min(J,k-J))
                middle = hankel(poly,k//2)
                lower = modular_rank_bound(middle,1000000007,1)
                assert lower >= min_rank or exact_rank(middle) >= min_rank
                if 12*k <= 13*m:
                    window_margins.append(lower - (m+1)//2)
                cases += 1
    print("Conditional window, sampled prime/form cases and least certified margin over ceil(m/2):",
          len(window_margins), min(window_margins))
    print(f"Weighted pivot and rank tests: {cases} prime/form combinations")


def short_quotients():
    """Exact ancillary bounded search. Discard translations by fixing both minima."""
    for height, side in ((3,3),(4,1)):
        ds = [(0,1)]+[(a,b) for a in range(1,height+1) for b in range(-height,height+1)
                        if gcd(a,b)==1]
        for m in (9,10):
            stride = 2*height*m+2*side+4
            counts = 0
            offsets = [x*stride+y for x in range(side) for y in range(side)]
            min_x = (1 << side)-1
            min_y = sum(1 << (x*side) for x in range(side))
            for sub in combinations(ds,m):
                f = 1
                for a,b in sub:
                    f ^= f << (a*stride+b)
                gens = [f << t for t in offsets]
                v = 0
                for t in range(1,1 << len(offsets)):
                    v ^= gens[v2(t)]
                    gray = t ^ (t >> 1)
                    if (gray & min_x) and (gray & min_y):
                        assert not (2*LOWER[m] <= v.bit_count() < 2*UPPER[m-1])
                counts += 1
            assert counts == comb(len(ds),m)
            print(f"Directions of height <= {height}, quotient side {side}, m={m}: {counts} sets")


def has_five_term_relation(values):
    """Find any signed zero sum on five distinct indices."""
    pair_sums = set()
    for k in range(2, len(values) - 2):
        j = k - 1
        for left in values[:j]:
            right = values[j]
            pair_sums.update((left + right, left - right, -left + right, -left - right))
        # The pair has indices < k. A global sign makes the coefficient of k positive.
        pivot = values[k]
        for a, b in combinations(values[k + 1:], 2):
            both = a + b
            difference = a - b
            if (pivot + both in pair_sums or pivot - both in pair_sums or
                    pivot + difference in pair_sums or pivot - difference in pair_sums):
                return True
    return False


def five_dihedral_orbits():
    """Nine-view, 15-point search with sign-changing reflections in the Eisenstein lattice."""
    assert has_five_term_relation([2, 3, 7, 17, 25])  # 2 - 3 - 7 - 17 + 25 = 0
    assert not has_five_term_relation([1, 3, 9, 27, 81])
    radius = 20
    signatures = []
    for x in range(-2*radius, 2*radius + 1):
        for y in range(-2*radius, 2*radius + 1):
            if x*x - x*y + y*y > radius*radius:
                continue
            u, v = x, y
            orbit = []
            for _ in range(3):
                orbit.extend(((u, v), (u - v, -v)))
                u, v = -v, u - v
            if len(set(orbit)) != 6 or min(orbit) != (x, y):
                continue
            labels = [a + 2*b for a, b in orbit]
            signature = 0
            for degree in (3, 5, 6, 7, 8):
                component = sum(label**degree if i % 2 == 0 else -label**degree
                                for i, label in enumerate(labels))
                signature = (signature << 64) + component
            signatures.append(signature)
    # Every genuine nine-direction ghost kills every one of the five moments.
    assert len(signatures) == 223
    assert not has_five_term_relation(signatures)
    print("No nine-view ghost of 15 points per colour among five of the 223 dihedral orbits.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true", help="also replay the bounded mask and dihedral-orbit searches")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    m = 1024
    r = (m+2)//3 - (m.bit_length()-1)
    assert (r*(m+2-r)+1)//2 == 115204
    finite_lower_bounds()
    check_witnesses()
    check_equality_cases()
    negative_controls()
    stress()
    if args.search:
        short_quotients()
        five_dihedral_orbits()
    print("All requested checks passed.")

