"""Exact joint Haar probability for small rational-turn instances. Exponential.
Specify a mask arc for every pixel, or pass None for Haar laws.
Subdivide a triangulated unit cube on modular comparisons of pixel phases.
Box lengths and site coordinates are integral. Polar data and arc parameters are rational.
"""
from fractions import Fraction as Q
from itertools import permutations, product
import math
from math import ceil, floor, factorial

from .illumination import placements, sector_inputs, polar_values
from .rationals import rational, _site, _integer, _flag


def failure_probability(shape, f, sites, start, width, exact_support=False,
                        require_nonzero=False, mask_arcs=None, tight=False):
    tight = _flag(tight, "tight")
    require_nonzero = _flag(require_nonzero, "require_nonzero")
    exact_support = _flag(exact_support, "exact_support")
    shape = _site(shape)
    if mask_arcs is not None:
        mask_arcs = {_site(p): arc for p,arc in mask_arcs.items()}
    from sympy import Matrix
    from sympy.matrices.normalforms import hermite_normal_form

    f = polar_values(f,"object")
    start,width = rational(start,"sector start"),rational(width,"sector width")
    sites = sector_inputs(shape, f, sites, start, width, tight)
    if require_nonzero and not sites <= f.keys():
        raise ValueError("required site unoccupied")
    # Optional independent uniform mask laws (start,length), in turns.
    if mask_arcs is not None and (len(mask_arcs) != math.prod(shape) or
            any(p not in mask_arcs for p in product(*map(range,shape)))):
        raise ValueError("mask arcs must cover the whole box")
    if mask_arcs is not None:
        laws = {}
        for pixel, arc in mask_arcs.items():
            try:
                start_turn, length = map(rational, arc)
            except (TypeError, ValueError, ZeroDivisionError, OverflowError) as err:
                raise ValueError(f"mask arc at {pixel} needs rational start and length") from err
            if not 0 < length <= 1:
                raise ValueError(f"mask arc length at {pixel} must be in (0,1]")
            laws[pixel] = start_turn, length
    models, characters = [], []
    for sign, src in placements(shape, f, exact_support):
        if require_nonzero and not sites <= src.keys():
            continue
        active = sorted(sites & src.keys())
        if len(active) < 2 or width == 1:
            if not tight or (active and width == 0):
                return Q(1)
            continue
        sites_used = sorted(set(active) | {src[x] for x in active})
        rows = [{p:sign*int(src[x]==p)-int(x==p) for p in sites_used} for x in active]
        phases = [sign*Q(f[src[x]][1]) for x in active]
        model = []
        for row,angle in zip(rows,phases):
            char = tuple((p,row[p]-rows[0][p]) for p in sites_used if row[p]!=rows[0][p])
            if char not in characters:
                characters.append(char)
            model.append((characters.index(char),(angle-phases[0])%1))
        models.append(model)
    if not models:
        return Q(0)
    coords = sorted({p for char in characters for p,_ in char})
    if coords and mask_arcs is not None:
        arcs = [laws[p] for p in coords]
        vectors = [tuple(dict(char).get(p,0)*arc[1] for p,arc in zip(coords,arcs))
                   for char in characters]
        shifts = [sum(dict(char).get(p,0)*arc[0] for p,arc in zip(coords,arcs))
                  for char in characters]
        models = [[(j,c+shifts[j]) for j,c in model] for model in models]
    elif coords:
        matrix = Matrix([[dict(char).get(p,0) for char in characters] for p in coords])
        basis = hermite_normal_form(matrix)
        coeff = basis.gauss_jordan_solve(matrix)[0]
        assert all(x.is_Integer for x in coeff)
        vectors = [
            tuple(map(int,coeff.col(j))) for j in range(len(characters))]
    else:
        vectors = [()] * len(characters)
    return arc_volume(models,vectors,width,tight)


def arc_volume(models,vectors,width,tight=False):
    """Haar volume of a union of arc-fit events with affine phase coordinates."""
    tight = _flag(tight, "tight")
    width = rational(width,"sector width")
    vectors = [tuple(rational(v,"phase coefficient") for v in row) for row in vectors]
    models = [[(_integer(j, "model index"),rational(c,"phase offset")) for j,c in row] for row in models]
    dim = len(vectors[0])

    def accepts(point):
        for model in models:
            a = [(c+sum(k*v for k,v in zip(vectors[j],point)))%1 for j,c in model]
            for y in a:
                offsets = {(x-y)%1 for x in a}
                if max(offsets) <= width and (not tight or width in offsets):
                    return True
        return False

    if dim == 0:
        return Q(accepts(()))
    cuts = set()
    for model in models:
        for j,c in model:
            for h,b in model:
                delta = tuple(i-k for i,k in zip(vectors[j],vectors[h]))
                if not any(delta):
                    continue
                low = sum(min(0,x) for x in delta)
                high = sum(max(0,x) for x in delta)
                for edge in (0,width):
                    offset = edge-c+b
                    for n in range(floor(low-offset)+1,ceil(high-offset)):
                        threshold = offset+n
                        if next(x for x in delta if x) < 0:
                            cuts.add((tuple(-x for x in delta),-threshold))
                        else:
                            cuts.add((delta,threshold))
    cuts = sorted(cuts)

    def integrate(vertices, i, volume):
        while i < len(cuts):
            row,b = cuts[i]
            heights = [sum(x*y for x,y in zip(row,v))-b for v in vertices]
            below = next((j for j,x in enumerate(heights) if x<0),None)
            above = next((j for j,x in enumerate(heights) if x>0),None)
            if below is None or above is None:
                i += 1
                continue
            t = Q(-heights[below],heights[above]-heights[below])
            middle = tuple(x+t*(y-x) for x,y in zip(vertices[below],vertices[above]))
            left,right = vertices.copy(),vertices.copy()
            left[above] = right[below] = middle
            return integrate(left,i,volume*t)+integrate(right,i,volume*(1-t))
        center = tuple(Q(sum(col),len(vertices)) for col in zip(*vertices))
        return volume if accepts(center) else Q(0)

    total = Q(0)
    for order in permutations(range(dim)):
        v = [0]*dim
        vertices = [tuple(v)]
        for j in order:
            v[j] = 1
            vertices.append(tuple(v))
        total += integrate(vertices,0,Q(1,factorial(dim)))
    return total
