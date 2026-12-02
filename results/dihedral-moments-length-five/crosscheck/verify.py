"""Exact ordered tensor check via integer polynomial evaluation and interpolation."""
from itertools import product
from math import comb, prod

x = [(8, 3), (-2, 5), (3, -5), (-2, -7), (18, 4)]
y = [(13, -2), (-7, -6), (-7, 3), (18, 5), (8, 0)]


def orbit(signal):
    return [tuple(signal[(a + s*i) % 5] for i in range(5))
            for a in range(5) for s in (1, -1)]


def tensor(signal, indices):
    # For degree <= 3, values at 0, 1, -1, 2 recover all coefficients.
    def value(t):
        vectors = orbit([a + t*b for a, b in signal])
        return sum(prod(v[i] for i in indices) for v in vectors)
    zero, plus, minus, two = map(value, (0, 1, -1, 2))
    linear_cubic = (plus - minus)//2
    quadratic = (plus + minus)//2 - zero
    cubic = (two - zero - 4*quadratic - 2*linear_cubic)//6
    return zero + 5*quadratic, linear_cubic + 4*cubic


def matches(left, right, degree):
    return all(tensor(left, indices) == tensor(right, indices)
               for indices in product(range(5), repeat=degree))


if __name__ == "__main__":
    for d in (1, 2, 3):
        assert matches(x, y, d)
    assert all(tensor(x, i) != (0, 0) for i in product(range(5), repeat=3))
    assert tuple(y) not in orbit(x) and len(set(orbit(x))) == 10
    # Five times the diagonal fourth moment is the sum of coordinate fourth powers.
    for signal, expected in ((x, (397315, 127560)), (y, (522315, 172560))):
        coefficients = [sum(comb(4, j) * a**(4-j) * b**j for a, b in signal)
                        for j in range(5)]
        assert (coefficients[0] + 5*coefficients[2] + 25*coefficients[4],
                coefficients[1] + 5*coefficients[3]) == expected
    # Swap adjacent entries. The mean and all single-site moments survive.
    control = y.copy()
    control[1], control[2] = control[2], control[1]
    assert matches(x, control, 1) and not matches(x, control, 3)
    print("155 ordered entries agree, 125 nonzero cubics, disjoint orbits, control rejected")
