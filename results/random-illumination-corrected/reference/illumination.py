"""Exact rational-turn phases. Objects and masks map coordinates to (radius, turns).
Object keys are precisely its nonzero support. Sector zero pixels are admissible.
Lattice coordinates and dimensions are integral. Radii and phase turns are rational.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from .rationals import rational, _site, _flag


def polar_values(mapping, name):
    return {_site(p):(rational(a, f"{name} radius at {p}"), rational(t, f"{name} phase at {p}"))
            for p,(a,t) in mapping.items()}


def rank_two(points):
    points = tuple(map(_site, points))
    if len(points) < 3:
        return False
    a, b, *rest = points
    for c in rest:
        for i, j in combinations(range(len(a)), 2):
            if (b[i]-a[i])*(c[j]-a[j]) != (b[j]-a[j])*(c[i]-a[i]):
                return True
    return False


def placements(shape, support, exact_support=False):
    """Yield (sign, {target:source}) for all nonidentity placements in the box."""
    exact_support = _flag(exact_support, "exact_support")
    shape = _site(shape)
    points = tuple(dict.fromkeys(map(_site,support)))
    if len(shape) < 2 or any(type(n) is not int or n < 1 for n in shape):
        raise ValueError("expected positive integer box lengths")
    if any(len(p) != len(shape) or any(type(x) is not int or not 0 <= x < n
               for x, n in zip(p, shape)) for p in points):
        raise ValueError("support outside box")
    if not rank_two(points):
        raise ValueError("affine support rank must be at least two")
    for sign in (1, -1):
        ranges = []
        for n, col in zip(shape, zip(*points)):
            vals = [sign*x for x in col]
            ranges.append(range(-min(vals), n-max(vals)))
        for shift in product(*ranges):
            if sign == 1 and not any(shift):
                continue
            sources = {tuple(sign*x+h for x,h in zip(p,shift)): p for p in points}
            if not exact_support or sources.keys() == set(points):
                yield sign, sources


def phase_unique(shape, support, sites, exact_support=False):
    """Each listed site is required nonzero with its true phase in a countable list."""
    exact_support = _flag(exact_support, "exact_support")
    shape = _site(shape)
    support, sites = set(map(_site,support)), set(map(_site,sites))
    if not sites <= support:
        raise ValueError("a phase site must be occupied")
    for sign, src in placements(shape, support, exact_support):
        if not sites <= src.keys():
            continue
        if len(sites) <= 1 or (sign == -1 and len(sites) == 2
                              and {src[x] for x in sites} == sites):
            return False
    return True


def _orbit_offsets(sign, src, phases, sites):
    groups = {}
    for x in sites & src.keys():
        p = src[x]
        key = frozenset((p,x)) if sign == -1 else x
        groups.setdefault(key, []).append(sign*phases[p])
    return list(groups.values())


def _group_distance(offsets):
    offsets = [rational(t,"phase") for t in offsets]
    if len(offsets) not in (1,2):
        raise ValueError("offsets require one or two phases")
    if len(offsets) == 1:
        return 0
    d = (offsets[1] - offsets[0]) % 1
    return min(d, 1-d)


def positive_probability(groups, width):
    width = rational(width,"sector width")
    distances = [_group_distance(group) for group in groups]
    return all(d <= width for d in distances) and sum(d == width for d in distances) <= 1


def _narrow_probability(groups, width):
    """One placement under uniform phases, 0 <= width < 1/2 (turns)."""
    width = rational(width,"sector width")
    if not 0 <= width < Q(1,2):
        raise ValueError("requires a sector narrower than a semicircle")
    lengths = [width-_group_distance(g) for g in groups]
    if not lengths:
        return Q(1)
    if min(lengths) < 0:
        return Q(0)
    return sum(prod(lengths[:i]+lengths[i+1:]) for i in range(len(lengths)))


def sector_inputs(shape, f, sites, start, width, tight=False):
    tight = _flag(tight, "tight")
    shape = _site(shape)
    start,width = rational(start,"sector start"),rational(width,"sector width")
    f = polar_values(f,"object")
    if not 0 <= width <= 1 or any(a <= 0 for a,_ in f.values()):
        raise ValueError("invalid sector width or nonpositive radius")
    sites = set(map(_site,sites))
    if any(len(p) != len(shape) or any(type(x) is not int or not 0 <= x < n
               for x,n in zip(p,shape)) for p in sites):
        raise ValueError("sector site outside box")
    if any((Q(f[x][1])-start) % 1 > width for x in sites & f.keys()):
        raise ValueError("true object violates sector")
    if tight:
        if width == 1:
            raise ValueError("endpoint tightness requires a proper arc")
        phases = {(Q(f[x][1])-start)%1 for x in sites & f.keys()}
        if not {0,width} <= phases:
            raise ValueError("true constrained values must attain both sector endpoints")
    return sites


def sector_unique(shape, f, sites, start, width, exact_support=False, require_nonzero=False, tight=False):
    """True iff a.s. unique for independent uniform phases (or equivalent laws)."""
    tight = _flag(tight, "tight")
    require_nonzero = _flag(require_nonzero, "require_nonzero")
    exact_support = _flag(exact_support, "exact_support")
    shape = _site(shape)
    f = polar_values(f,"object")
    start, width = rational(start,"sector start"), rational(width,"sector width")
    sites = sector_inputs(shape, f, sites, start, width, tight)
    if require_nonzero and not sites <= f.keys():
        raise ValueError("true object vanishes at a required site")
    phases = {x: Q(v[1]) for x,v in f.items()}
    for sign, src in placements(shape, f, exact_support):
        if require_nonzero and not sites <= src.keys():
            continue
        groups = _orbit_offsets(sign, src, phases, sites)
        if tight and width > 0:
            # Attainment by distinct orbit centers is a null event. A pair
            # attaining both endpoints pins the rotation to a finite list.
            for j,g in enumerate(groups):
                if any((a-b)%1 == width for a in g for b in g):
                    if all(_group_distance(h) < width for i,h in enumerate(groups) if i != j):
                        return False
        elif (groups or not tight) and positive_probability(groups, width):
            return False
    return True


def partner(shape, f, mask, sites, *, sector=None, allowed=None,
            exact_support=False, require_nonzero=False, tight=False):
    """Return a feasible inequivalent translate/twin, or None. By default fix
    the true phases. allowed[x] can instead list finitely many allowed phases.
    sector=(start,width), in turns. None is conclusive on the irreducible locus.
    """
    tight = _flag(tight, "tight")
    require_nonzero = _flag(require_nonzero, "require_nonzero")
    exact_support = _flag(exact_support, "exact_support")
    if allowed is not None:
        allowed = {_site(p): values for p,values in allowed.items()}
    shape = _site(shape)
    sites = set(map(_site,sites))
    f, mask = polar_values(f,"object"), polar_values(mask,"mask")
    if len(mask) != prod(shape) or any(p not in mask for p in product(*map(range,shape))):
        raise ValueError("mask must cover the whole box")
    if any(a <= 0 for a,_ in (*mask.values(), *f.values())):
        raise ValueError("all stored radii must be positive")
    if tight and sector is None:
        raise ValueError("tightness requires a sector")
    if sector is not None and allowed is not None:
        raise ValueError("choose one prior")
    if sector is not None:
        start, width = map(rational,sector)
        sector_inputs(shape, f, sites, start, width, tight)
    if (sector is None or require_nonzero) and not sites <= f.keys():
        raise ValueError("required phase undefined")
    if sector is None:
        targets = {x: {rational(t,"allowed phase")%1 for t in allowed[x]} if allowed is not None
                   else {Q(f[x][1])%1} for x in sites}
        if any(Q(f[x][1])%1 not in targets[x] for x in sites):
            raise ValueError("true object violates phase lists")
    for sign, src in placements(shape, f, exact_support):
        if (sector is None or require_nonzero) and not sites <= src.keys():
            continue
        g = {}
        for x,p in src.items():
            a, u = f[p]
            b, v = mask[p]
            c, w = mask[x]
            g[x] = Q(a)*Q(b)/Q(c), (sign*(Q(u)+Q(v))-Q(w))%1
        if g.keys() == f.keys() and all(g[x][0] == f[x][0] for x in g):
            if len({(v-Q(f[x][1]))%1 for x,(_,v) in g.items()}) == 1:
                continue
        active = sites & g.keys()
        if not active:
            if tight:
                continue
            return g
        if sector is not None:
            rotations = [start-g[x][1] for x in active]
        else:
            x = min(active)
            rotations = [t-g[x][1] for t in targets[x]]
        for rot in rotations:
            turns = {x:(v+rot)%1 for x,(_,v) in g.items()}
            if sector is not None:
                offsets = {(turns[x]-start)%1 for x in active}
                valid = max(offsets) <= width and (not tight or {0,width} <= offsets)
            else:
                valid = all(turns[x] in targets[x] for x in active)
            if valid:
                return {x:(g[x][0],turns[x]) for x in g}
    return None


def placement_probability(groups, width):
    """Exact for rational turns, every width. Large denominators and orbit
    counts can be expensive for wide sectors. See PROOF.md for the partition."""

    width = rational(width,"sector width")
    groups = [[rational(t,"phase") for t in group] for group in groups]
    if not 0 <= width <= 1 or any(len(g) not in (1,2) for g in groups):
        raise ValueError("invalid sector or group")
    if width < Q(1,2):
        return _narrow_probability(groups,width)
    if not groups or width == 1:
        return Q(1)
    if sum(map(len, groups)) <= 2:
        return Q(1)  # Any two points fit in a closed semicircle.
    # Fix the first independent orbit center by a common rotation. Integrate
    # the modular comparisons directly, independent of the input denominator.
    from .joint import arc_volume
    k=len(groups)
    vectors=[tuple(int(i==j) for j in range(1,k)) for i in range(k)]
    model=[(i,(Q(t)-Q(group[0]))%1) for i,group in enumerate(groups) for t in group]
    return arc_volume([model],vectors,width)
