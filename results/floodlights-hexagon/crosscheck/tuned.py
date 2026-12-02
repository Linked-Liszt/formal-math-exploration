"""Place the isolated vertices just beyond angular grid intersections, on both sides."""

from frontier import trial
from random import Random
from math import sin, cos, pi
import sys


def intersect(a, b):
    return 2 * sin(a) * sin(b) / sin(a + b), sin(b - a) / sin(a + b)


def cases():
    rng = Random(90127)
    for k in range(150):
        for n in (26, 25, 24, 23):
            q = 5 if k % 3 else 4
            step = 1.0003 * pi / (n * q)
            offsets = tuple(rng.choice([0.25, 0.5, 0.75]) for _ in range(2))

            def corner(angles):
                # Move a little past each extremal grid ray, away from the base.
                pair = []
                for a, f in zip(angles, offsets):
                    i = round(a * pi / 180 / step - f)
                    pair.append((i + f + (0.04 if a > 0 else -0.04)) * step)
                return intersect(*pair)

            h = rng.uniform(60, 66)
            v = rng.uniform(0, 5)
            a = rng.uniform(41, 51)
            b = rng.uniform(103, 112)
            left = corner((-b, -a))
            top = corner((-a + rng.uniform(-4, 4), -b + rng.uniform(-4, 4)))
            tip = corner((h + v, h - v))
            yield n, q, (n - 3) // 2, [left, tip, top], offsets


if __name__ == "__main__":
    for k, case in enumerate(cases()):
        answer = trial(sys.argv[1], *case)
        print(k, *case, answer, flush=True)
