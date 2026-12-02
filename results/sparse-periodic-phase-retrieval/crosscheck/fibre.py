"""Solve the full real, prescribed-support fibre at period ten from its data."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from random import Random

S = (0, 1, 2, 5, 7)


def correlation(signal):
    return tuple(sum(v * signal[(i + lag) % len(signal)] for i, v in enumerate(signal))
                 for lag in range(len(signal)))


def embed(weights):
    x = [0] * 10
    for site, weight in zip(S, weights):
        x[site] = weight
    return tuple(x)


def sqrt_rational(value):
    value = Q(value)
    root = Q(isqrt(value.numerator), isqrt(value.denominator))
    assert root * root == value
    return root


def fibre(data):
    channels = [tuple(data[j] + sign * data[j + 5] for j in range(3))
                for sign in (1, -1)]
    (norm1, edge1, end1), (norm2, edge2, end2) = channels
    square = Q(edge1**2 - edge2**2, norm1 + 2*end1 - norm2 - 2*end2)
    for b in (sqrt_rational(square), -sqrt_rational(square)):
        ends = []
        for norm, edge, end in channels:
            total = edge / b
            assert norm == total**2 - 2*end + b*b
            delta = sqrt_rational(total**2 - 4*end)
            ends.append([((total+s*delta)/2, (total-s*delta)/2) for s in (1, -1)])
        for (a, c), (u, w) in product(*ends):
            yield embed(((a+u)/2, b, (c+w)/2, (a-u)/2, (c-w)/2))


def orbit_key(x):
    return min(tuple(sign*x[(step*j+shift) % 10] for j in range(10))
               for sign, step, shift in product((1,-1), (1,-1), range(10)))


if __name__ == '__main__':
    rng = Random(17033)
    for weights in [(2,4,6,8,10)] + [
            tuple(Q(rng.randrange(1,201), rng.randrange(1,100)) for _ in S)
            for _ in range(40)]:
        x = embed(weights)
        data = correlation(x)
        solutions = set(fibre(data))
        assert x in solutions and all(correlation(y) == data for y in solutions)
        assert len(solutions) == 8 and len({orbit_key(y) for y in solutions}) == 2
    assert embed((5,4,3,11,7)) in set(fibre(correlation(embed((2,4,6,8,10)))))
    assert embed((5,4,3,11,8)) not in set(fibre(correlation(embed((2,4,6,8,10)))))
    print('41 complete prescribed-support fibres: eight points, two intrinsic orbits each.')
