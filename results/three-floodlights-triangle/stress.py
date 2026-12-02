"""Floating-point search and Cartesian spot checks. Outside the exact certificate."""
from cmath import phase
from itertools import permutations
from math import cos, prod, radians, sin
from random import Random

rng = Random(981120)
counts = [0, 0]
geometry_checks = 0


def split(total):
    p, q = sorted((rng.uniform(0, total), rng.uniform(0, total)))
    return [p, q - p, total - q]


def check_aims(corners, row):
    """Recover a triangle from its angles, then test rays at barycentric mesh points."""
    A, B, C = map(radians, corners)
    v = [0j, 1+0j, sin(B) / sin(C) * complex(cos(A), sin(A))]
    for clockwise in (False, True):
        if clockwise:
            v = [z.conjugate() for z in v]
        for j in range(11):
            for k in range(11-j):
                x = (j * v[0] + k * v[1] + (10-j-k) * v[2]) / 10
                illuminated = False
                for i in range(3):
                    if abs(x - v[i]) < 1e-14:
                        illuminated = True
                        break
                    t = phase((x - v[i]) / (v[(i+1) % 3] - v[i]))
                    if clockwise:
                        t = -t
                    if -1e-12 <= t <= radians(row[i]) + 1e-12:
                        illuminated = True
                        break
                if not illuminated:
                    return False
    return True


def test(corners, lights):
    global geometry_checks
    if max(lights) >= min(corners):
        counts[0] += 1
        return
    numerator = prod(sin(radians(a)) for a in lights)
    margins = {
        row: numerator - prod(sin(radians(A - a)) for A, a in zip(corners, row))
        for row in permutations(lights)
    }
    cyclic = [tuple(lights[k:] + lights[:k]) for k in range(3)]
    best = max(cyclic, key=margins.get)
    if margins[best] < -1e-14:
        raise ValueError((corners, lights, margins))
    if counts[1] % 100 == 0:
        if not check_aims(corners, best):
            raise ValueError(("uncovered mesh point", corners, best))
        geometry_checks += 1
    counts[1] += 1


for _ in range(100_000):
    test(split(180), split(120))
    weights = split(1)
    lights = [40 + 58*(w-1/3)*rng.random() for w in weights[:2]]
    lights.append(120-sum(lights))
    largest = max(lights)
    if largest < 60:
        test([largest + (180-3*largest)*w for w in split(1)], lights)

for k in range(1, 46):
    e = 2.0**-k
    for corners in ([e, e, 180-2*e], [60-e, 60, 60+e], [60-e/4, 60, 60+e/4], [60]*3):
        for lights in ([e, e, 120-2*e], [e, 60-e/2, 60-e/2], [40-e, 40, 40+e]):
            test(corners, lights)

if check_aims([60]*3, [10]*3):
    raise ValueError("Cartesian negative control unexpectedly covered")
print(f"{sum(counts)} cases: {counts[0]} full corner, {counts[1]} product test.")
print(f"{geometry_checks} Cartesian meshes in both orientations; negative control rejected.")
