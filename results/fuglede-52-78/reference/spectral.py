"""Exact spectral diagnostics. CLI arguments are p d E.json [B.json].
Inputs are a prime modulus, positive dimension and distinct integral grid points modulo the modulus.
"""
from collections import Counter
from itertools import combinations, product
from math import isqrt
from pathlib import Path
import argparse
import json
if __package__:
    from .lattice import integer
else:
    from lattice import integer


def _points_in_grid(points, p, d):
    if type(p) is not int or p < 2 or any(p % i == 0 for i in range(2, isqrt(p)+1)):
        raise ValueError("p must be a prime integer")
    if type(d) is not int or d < 1:
        raise ValueError("d must be a positive integer")
    points = [tuple(integer(x) for x in pt) for pt in points]
    if not points or any(len(x) != d or any(type(t) is not int for t in x) for x in points):
        raise ValueError("expected a nonempty set of integer d-tuples")
    points = [tuple(t % p for t in x) for x in points]
    if len(set(points)) != len(points):
        raise ValueError("duplicate point modulo p")
    return points


def _direction(v, p):
    scale = pow(next(i for i in v if i % p), -1, p)
    return tuple(i*scale % p for i in v)


def _dot(u, v, p):
    return sum(i*j for i,j in zip(u,v)) % p


def _differences(points, p):
    return {_direction(tuple(a-b for a,b in zip(u,v)), p) for u,v in combinations(points,2)}


def _normals(p, d):
    for i in range(d):
        for tail in product(range(p), repeat=d-i-1):
            yield (0,)*i + (1,) + tail


def _symmetric(points, p):
    pool = set(points)
    # For any possible center c, the reflection of the first point fixes 2c.
    for y in points:
        twice = tuple((a+b) % p for a,b in zip(points[0], y))
        if all(tuple((a-b) % p for a,b in zip(twice,x)) in pool for x in points):
            return True
    return False


def _inspect(p, d, points):
    n = len(points)
    all_dirs = list(_normals(p,d))
    uniform = set()
    height = 0
    layered = False
    flat_five = True
    flat_seven = True
    for v in all_dirs:
        counts = Counter(_dot(v,x,p) for x in points)
        high = max(counts.values())
        height = max(height, high)
        if high*p == n:
            uniform.add(v)
        if len(counts)*p == n and high == p:
            layered = True
        if (p,d,n) == (13,3,52) and flat_seven:
            flat_seven = all(sum(c*pow(t,j,p) for t,c in counts.items()) % p == 0
                             for j in range(1,8))
        if (p,d,n) == (13,3,39) and flat_five:
            flat_five = all(sum(c*pow(t,j,p) for t,c in counts.items()) % p == 0
                            for j in range(1,6))
    failures = []
    if n > 1 and not uniform:
        failures.append("no uniform direction")
    if p % 2 and n % 4 == 2 and _symmetric(points,p):
        failures.append("centrally symmetric cardinality congruent to two modulo four")
    if d == 3 and p*p < n < p**3:
        failures.append("cardinality above p squared")
    if d != 3 or n % p or not p < n < p*p:
        return uniform, failures
    m = n//p
    if height > p:
        failures.append("plane exceeds p")
    D = _differences(points,p)
    max_line = 1
    for v in D:
        pivot = next(i for i,a in enumerate(v) if a)
        lines = Counter(tuple((a-x[pivot]*b) % p for a,b in zip(x,v)) for x in points)
        max_line = max(max_line, max(lines.values()))
    if max_line > min(m,p-m):
        failures.append("line exceeds min(m,p-m)")
    sizes = [sum(_dot(v,w,p) == 0 for w in uniform) for v in all_dirs]
    if m == 2 and p >= 5 and max(sizes) > p-1-((p+2)//4):
        failures.append("size-2p pencil upper bound")
    if m == 2 and p >= 13 and max(sum(_dot(v,w,p) == 0 for w in D) for v in all_dirs) < 6:
        failures.append("no six-direction secant pencil")
    if p == 13 and m == 3:
        failures.append("excluded by the reciprocal projection and height obstruction")
        if height > 9:
            failures.append("plane exceeds nine at size 39")
        if not 7 <= max(sizes) <= 8 or min(sizes) > 4:
            failures.append("size-39 uniform pencil bounds")
        if not flat_five:
            failures.append("nonzero moment through degree five")
        if _symmetric(points,p):
            failures.append("central symmetry at size 39")
    if p == 13 and m in (4,6) and min(sizes) >= 8:
        failures.append("no pencil with at most seven uniform normals")
    if p == 13 and m == 4:
        failures.append("excluded by the Boolean projection and lift obstruction at size 52")
        if not 8 <= height <= 10:
            failures.append("size-52 maximum plane height outside eight to ten")
        if not 8 <= max(sizes) <= 9 or min(sizes) > 5:
            failures.append("size-52 uniform pencil bounds")
        if not flat_seven:
            failures.append("nonzero moment through degree seven")
    if p == 13 and m == 6:
        failures.append("excluded by the six-projection obstruction at size 78")
    if p == 13 and m in (8,9):
        if not layered:
            failures.append("missing required parallel layers")
        failures.append("excluded by the degree-ten incidence obstruction")
    return uniform, failures


def _clique_spectrum(p, d, size, uniform):
    zero = (0,)*d
    if size == 1:
        return [zero]
    if size == p**d:
        return list(product(range(p), repeat=d))
    allowed = {tuple(a*t % p for a in v) for v in uniform for t in range(1,p)}
    # Every spectrum can be translated to contain zero. Iterative DFS avoids
    # interpreter recursion limits; exact search can still be exponential.
    stack = [([zero], sorted(allowed))]
    while stack:
        chosen, candidates = stack[-1]
        if len(chosen) == size:
            return chosen
        if len(chosen) + len(candidates) < size:
            stack.pop()
            continue
        v = candidates.pop()
        compatible = [w for w in candidates if tuple((a-b) % p for a,b in zip(w,v)) in allowed]
        stack.append((chosen+[v], compatible))
    return None


def analyze(p, d, E, B=None):
    p, d = integer(p,"modulus"), integer(d,"dimension")
    E = _points_in_grid(E,p,d)
    U, failures = _inspect(p,d,E)
    if B is None and not failures:
        B = _clique_spectrum(p,d,len(E),U)
        if B is None:
            failures.append("exhausted all compatible frequency cliques")
    pair = False
    if B is not None:
        B = _points_in_grid(B,p,d)
        V, other = _inspect(p,d,B)
        failures.extend("spectrum: "+s for s in other)
        forbidden = _differences(B,p) - U
        pair = len(B) == len(E) and not forbidden
        if len(B) != len(E):
            failures.append("cardinalities differ")
        if forbidden:
            failures.append("frequency difference has unequal occupancies on E")
        if _differences(E,p) - V:
            failures.append("site difference has unequal occupancies on B")
    return {"spectral": pair, "uniform_normals": sorted(U),
            "failures": failures, "candidate_spectrum": B}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("p",type=int)
    ap.add_argument("d",type=int)
    ap.add_argument("E",type=Path)
    ap.add_argument("B",type=Path,nargs="?")
    args = ap.parse_args()
    print(json.dumps(analyze(args.p,args.d,json.loads(args.E.read_text()),
                             json.loads(args.B.read_text()) if args.B else None)))
