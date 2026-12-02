"""Fourier-Gram positivity certificate for the three 60-degree rotations."""

from flint import arb, acb
from schedules import cross


def positive(x, y):
    norm = (1 + x * x + y * y).sqrt()
    pnorm = (1 + x * x).sqrt()
    if not norm > 0 or not pnorm > 0:
        return False
    k = (x / norm, y / norm, 1 / norm)
    p = (1 / pnorm, 0, -x / pnorm)
    q = cross(k, p)
    n = 0
    b = acb(0)
    c = acb(0)
    for j in range(3):
        s = 4 * (1 - k[j] ** 2)
        if s > 1:
            # p,q components of the unit bisector give exp(2 i phi).
            z = 4 * acb(p[j], q[j]) ** 2 / s
            u = 2 / s - 1
            n += 2
            b += 2 * u * z
            c += 2 * (2 * u * u - 1) * z * z
    # Leading principal minors of the retained 3x3 Hermitian Gram minus 9/16 I.
    t = arb(n) - arb(9) / 16
    b2 = b.real**2 + b.imag**2
    c2 = c.real**2 + c.imag**2
    return (
        t > 0
        and t * t - b2 > 0
        and t**3 - t * (2 * b2 + c2) + 2 * (b * b * c.conjugate()).real > 0
    )


def certificate():
    stack = [(0, 0, 0)]
    leaves = deep = 0
    while stack:
        i, j, d = stack.pop()
        width = 2.0 ** (-d - 1)
        x, y = (arb((2 * h + 1) * width, width) for h in (i, j))
        if positive(x, y):
            leaves += 1
            deep = max(deep, d)
        else:
            if d >= 24:
                raise ValueError((i, j, d))
            stack.extend((2 * i + a, 2 * j + b, d + 1) for a in (0, 1) for b in (0, 1))
    return leaves, deep


if __name__ == "__main__":
    print("kappa <= 8; leaf cells and maximum depth", certificate())
