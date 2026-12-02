"""Exact character-basis and translate-complement searches for small prime grids.

Input points are distinct tuples of equal positive length. A search returns
a list of tuples, or None after exhausting the choices. The clique and
exact-cover algorithms have exponential worst-case running time.
The modulus and coordinates accept exact integer spellings.
"""
from itertools import combinations, product
from math import isqrt
if __package__:
    from .lattice import integer
else:
    from lattice import integer


def _points(p, points):
    if p < 2 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        raise ValueError("the modulus must be prime")
    points = [tuple(integer(x) for x in pt) for pt in points]
    if not points or not points[0]:
        raise ValueError("expected a nonempty subset in positive dimension")
    dim = len(points[0])
    if any(len(v) != dim or any(not isinstance(x, int) for x in v) for v in points):
        raise ValueError("expected integer coordinates of common dimension")
    reduced = [tuple(x % p for x in v) for v in points]
    if len(set(reduced)) != len(reduced):
        raise ValueError("duplicate point modulo p")
    return reduced


def _difference(p, a, b):
    return tuple((x-y) % p for x, y in zip(a, b))


def _uniform(p, points, normal):
    counts = [0] * p
    for x in points:
        counts[sum(a*b for a, b in zip(x, normal)) % p] += 1
    return min(counts) == max(counts)


def is_spectrum(p, points, frequencies):
    p = integer(p,"modulus")
    points = _points(p, points)
    frequencies = _points(p, frequencies)
    if len(points) != len(frequencies) or len(points[0]) != len(frequencies[0]):
        return False
    normals = {_difference(p, a, b) for a, b in combinations(frequencies, 2)}
    return all(_uniform(p, points, v) for v in normals)


def find_spectrum(p, points):
    p = integer(p,"modulus")
    points = _points(p, points)
    dim = len(points[0])
    zero = (0,) * dim
    if len(points) == 1:
        return [zero]
    if len(points) % p:
        return None
    allowed = {v for v in product(range(p), repeat=dim) if _uniform(p, points, v)}

    def extend(chosen, candidates):
        if len(chosen) == len(points):
            return chosen
        for i, v in enumerate(candidates):
            if len(chosen) + len(candidates) - i < len(points):
                break
            compatible = [w for w in candidates[i+1:] if _difference(p, w, v) in allowed]
            answer = extend(chosen + [v], compatible)
            if answer is not None:
                return answer
        return None

    return extend([zero], sorted(allowed))


def find_tiling_complement(p, points):
    p = integer(p,"modulus")
    points = _points(p, points)
    dim = len(points[0])
    if p**dim % len(points):
        return None
    grid = set(product(range(p), repeat=dim))

    def extend(shifts, uncovered):
        if not uncovered:
            return shifts
        target = min(uncovered)
        for a in points:
            t = _difference(p, target, a)
            tile = {tuple((x+y) % p for x, y in zip(v, t)) for v in points}
            if tile <= uncovered:
                result = extend(shifts + [t], uncovered - tile)
                if result is not None:
                    return result
        return None

    return extend([(0,) * dim], grid - set(points))
