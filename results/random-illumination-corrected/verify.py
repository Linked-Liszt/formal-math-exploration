"""Exact checks. Python + SymPy. One process, below 200 MB."""
from functools import lru_cache
import itertools as it
import unittest
from fractions import Fraction as Q
from reference import test_illumination
from reference.illumination import (rank_two, placements, phase_unique,
                                    positive_probability, placement_probability)


def subsets(points):
    for k in range(len(points)+1):
        yield from it.combinations(points,k)


@lru_cache(None)
def anchored_sector_check(groups, width):
    """A distinct test: condition on which site hits the left endpoint.
    In other character groups measure admissible rotations by their open
    angular cells, retaining deterministic equalities in the anchor group."""
    def fits(group, rotation):
        return all((v+rotation)%1 <= width for v in group)
    interior = []
    for group in groups:
        cuts = sorted({(-v)%1 for v in group} | {(width-v)%1 for v in group})
        ends = cuts[1:]+[cuts[0]+1]
        interior.append(any(fits(group,(a+b)/2) for a,b in zip(cuts,ends)))
    ok = not groups or any(all(interior[:i]+interior[i+1:]) and
                           any(fits(group,-v) for v in group)
                           for i,group in enumerate(groups))
    assert ok == positive_probability(groups,width)
    return ok


def exhaustive(shape):
    # Enumerate independently by mapping an anchor source to every target,
    # and represent the actual mask monomials by their exponent vectors.
    points = list(it.product(*map(range,shape)))
    idx = {p:i for i,p in enumerate(points)}
    supports = verdicts = matrices = sector_checks = 0
    for support in subsets(points):
        if not rank_two(support):
            continue
        supports += 1
        alternatives = []
        for anchor in points:
            for sign in (1,-1):
                if sign == 1 and anchor == support[0]:
                    continue
                targets = [tuple(b+sign*(x-a) for b,x,a in zip(anchor,p,support[0]))
                           for p in support]
                if not all(p in idx for p in targets):
                    continue
                rows = {}
                for x,p in zip(targets,support):
                    row = [0]*len(points)
                    row[idx[x]] -= 1
                    row[idx[p]] += sign
                    rows[x] = tuple(row)
                # Every occupied subset H; arbitrary additional zero sites
                # leave these phase tests unchanged. One deterministic object
                # phase pattern at each width, plus exhaustive 2x2 labels below.
                for width in (Q(1,4),Q(1,2),Q(3,4)):
                    phases = {x:sign*width*(idx[p]%2) for x,p in zip(targets,support)}
                    for active in subsets(targets):
                        groups = {}
                        for x in active:
                            groups.setdefault(rows[x],[]).append(phases[x])
                        key = tuple(sorted(tuple(sorted(g)) for g in groups.values()))
                        anchored_sector_check(key,width)
                        sector_checks += 1
                alternatives.append(rows)
                matrices += 1
                # Verify all distinct characters are linearly independent via
                # exact elimination modulo 3 (a nonzero minor lifts over Q).
                assert len(set(rows.values())) >= 2
                basis = {}
                for row in set(rows.values()):
                    v = list(row)
                    for j in range(len(points)):
                        if v[j]%3:
                            if j not in basis:
                                basis[j] = [(a*pow(v[j]%3,-1,3))%3 for a in v]
                                break
                            v = [(a-v[j]*b)%3 for a,b in zip(v,basis[j])]
                    else:
                        raise AssertionError("dependent characters")
                assert len(basis) == (len(support) if sign==1 else
                                      len({frozenset((x,p)) for x,p in zip(targets,support)}))
        assert len(list(placements(shape,support))) == len(alternatives)
        for sites in subsets(support):
            unique = not any(all(x in rows for x in sites) and
                             len({rows[x] for x in sites}) <= 1 for rows in alternatives)
            assert phase_unique(shape,support,sites) == unique
            verdicts += 1
    print(shape, "rank>=2 supports", supports, "phase priors", verdicts,
          "placement matrices", matrices, "sector restrictions", sector_checks)


def symbolic():
    import sympy as s
    a,b,c,d,h,t,u,v = s.symbols('a b c d h t u v', nonzero=True)
    # Inversion is formal conjugation on the torus.
    inv = {z:1/z for z in (a,b,c,d,h,t,u,v)}
    def wave(obj,mask):
        return sum(k*m*z for k,m,z in zip(obj,mask,(1,v,u,u*v)))
    def intensity(obj,mask):
        w = wave(obj,mask)
        return w*w.xreplace(inv)
    f = [1,3,4,2*h]
    g = [2,4*h*a*d/(b*c),3*h*a*d/(b*c),h]
    assert s.cancel(intensity(f,(a,b,c,d))-intensity(g,(a,b,c,d))) == 0
    # Phase-uncertain pair (first mask), and its uncoded second exposure.
    for mask,new in [((a,b,c,d),(t/d,t/c,t/b,t/a)), ((1,)*4,(1,)*4)]:
        assert s.cancel(intensity([1,3,4,2],mask)-intensity([2,4,3,1],new)) == 0
    # Independent autocorrelation elimination on a padded triangle.
    # Gauge the first masked entry to x real positive. Original masked entries
    # are (1,2i,3,0). Solve over the complexification of the real coordinates.
    x,y,Y,z,Z,t,T = variables = s.symbols('x y Y z Z t T', real=True)
    obj = [x,y+s.I*Y,z+s.I*Z,t+s.I*T]
    src = [1,2*s.I,3,0]
    points = list(it.product(range(2),repeat=2))
    def lag(values,i,j):
        return sum(values[k]*s.conjugate(values[l]) for k,p in enumerate(points)
                   for l,q in enumerate(points) if (p[0]-q[0],p[1]-q[1]) == (i,j))
    equations = []
    for ij in it.product(range(-1,2),repeat=2):
        delta = s.expand_complex(lag(obj,*ij)-lag(src,*ij))
        equations.extend(delta.as_real_imag())
    aux = s.Symbol('aux')
    gb = s.groebner(equations+[aux*x-1],aux,*variables,order='lex')
    for pol in [x*x-1,y,Y-2*x,z-3*x,Z,t,T]:
        assert gb.reduce(pol)[1] == 0
    print("Laurent identities and triangle Groebner fiber verified")
    # Full square with a genuinely informative adjacent-anchor prior. The top
    # two masked entries have phase zero, so substitute Y=0 before eliminating.
    src = [1,2,3,4*s.I]
    equations = []
    for ij in it.product(range(-1,2),repeat=2):
        delta = s.expand_complex(lag(obj,*ij)-lag(src,*ij)).subs(Y,0)
        equations.extend(delta.as_real_imag())
    gb = s.groebner(equations, x,y,z,Z,t,T, order='lex')
    for pol in [x*x-1,y-2*x,z-3*x,Z,t,T-4*x]:
        assert gb.reduce(pol)[1] == 0
    print("Full square: adjacent phases and positive first entry give singleton Groebner fiber")
    # Conditional success of the uncertain-mask twin with independent uniform
    # calibration errors. Normalize each error to a unit interval first.
    e,j = s.symbols('e j', real=True)
    distance = 2*s.integrate(s.integrate(e-j,(j,0,e)),(e,0,1))
    assert distance == s.Rational(1,3)
    delta = s.Rational(1,16)
    assert 2*delta*(1-distance) == s.Rational(1,12) > 4*(2*delta)**2


def sector_cells():
    # Exhaust every subset of a placed full 2x2 object, all binary endpoint
    # phases and widths on both sides of a semicircle. Direct order-cell count,
    # independent of the short-arc formula and the orbital positivity test.
    checks = 0
    for width in (Q(0), Q(1,4), Q(1,2), Q(3,4)):
        for bits in it.product((0,1),repeat=4):
            for sites in subsets(range(4)):
                groups = [[bits[3-i]*width for i in pair if i in sites]
                          for pair in ((0,3),(1,2))]
                groups = [g for g in groups if g]
                hits = 0
                for j in range(4):
                    phases = [a+(Q(2*j+1,8) if k else 0)
                              for k,g in enumerate(groups) for a in g]
                    hits += not phases or any(all((v-p)%1 <= width for v in phases) for p in phases)
                assert (hits>0) == positive_probability(groups,width)
                assert Q(hits,4) == placement_probability(groups,width)
                checks += 1
    print("Independent sector cell checks:",checks)


if __name__ == '__main__':
    suite = unittest.defaultTestLoader.loadTestsFromModule(test_illumination)
    if not unittest.TextTestRunner().run(suite).wasSuccessful():
        raise SystemExit(1)
    symbolic()
    sector_cells()
    for shape in ((2,2),(2,3),(3,2),(3,3),(2,2,2)):
        exhaustive(shape)
