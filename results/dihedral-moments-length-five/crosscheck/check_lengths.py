"""Independent generic sign and kernel count for lengths 3 through 10 (stdlib)."""
from fractions import Fraction
from functools import reduce
from itertools import combinations, combinations_with_replacement, product
from math import gcd


def cubic_rows(n):
    # Fix the sign of the even-length Nyquist mode by choosing a shift.
    k = (n - 1) // 2
    rows = set()
    for indices in combinations_with_replacement(range(1, n), 3):
        if sum(indices) % n == 0:
            row = tuple(indices.count(i) - indices.count(n-i)
                        for i in range(1, k+1))
            if any(row):
                rows.add(max(row, tuple(-a for a in row)))
    return sorted(rows)


def det(rows):
    if not rows:
        return 1
    return sum((-1)**j * value * det([r[:j] + r[j+1:] for r in rows[1:]])
               for j, value in enumerate(rows[0]))


def counts(n):
    rows = cubic_rows(n)
    k = len(rows[0])
    minors = [(basis, det(basis)) for basis in combinations(rows, k)]
    degree = reduce(gcd, (d for _, d in minors), 0)
    basis, denominator = next((b, d) for b, d in minors if d)
    supports = []
    for row in rows:
        # Express each row in a common basis by Cramer's rule.
        coeffs = [Fraction(det(basis[:i] + (row,) + basis[i+1:]), denominator)
                  for i in range(k)]
        assert all(sum(c*r[j] for c, r in zip(coeffs, basis)) == row[j]
                   for j in range(k))
        supports.append([i for i, c in enumerate(coeffs) if c])
    # A generic signed row tuple stays in the image subtorus precisely when
    # the sign is constant across the basis support of every dependent row.
    choices = sum(all(len({signs[i] for i in support}) == 1 for support in supports)
                  for signs in product((1, -1), repeat=k))
    shifts = n if n % 2 else n//2
    assert degree == shifts  # gcd of maximal minors is the kernel order (Smith form)
    return degree, choices//2


if __name__ == "__main__":
    for n in range(3, 11):
        degree, orbits = counts(n)
        assert orbits == (2 if n == 5 else 1)
        print(f"n={n:2}  kernel={degree:2}  dihedral orbits={orbits}")
