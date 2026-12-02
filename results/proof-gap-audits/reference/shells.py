"""A monomial shell design for the full Cartan-product marching equations.
Dimension, indices and shell degrees are exact integers.
"""
if __package__:
    from .scalars import integer
else:
    from scalars import integer
from itertools import combinations_with_replacement


def _tuples(indices, degree):
    return list(combinations_with_replacement(indices,degree))


def bands(n, degree):
    """Coordinates in the quotient by sum x_i²; tuples encode monomials.
    In dimension three use binary forms instead (a single s-exponent).
    """
    n, degree = integer(n, "dimension"), integer(degree, "degree")
    if n==3:
        return [0,degree,2*degree]
    pivot = (n+1)//2
    left=[t for t in _tuples(range(pivot),degree) if t.count(0)<2]
    return left + _tuples(range(pivot,n),degree)


def pairs(n, degree):
    """One (lower degree, shell index, shell index) per target coordinate."""
    n = integer(n, "n")
    degree = integer(degree, "degree")
    rows={}
    for i in range(1, degree//2+1):
        for r,a in enumerate(bands(n,i)):
            for t,b in enumerate(bands(n,degree-i)):
                if n==3:
                    mon=a+b
                else:
                    mon=tuple(sorted(a+b))
                    if mon.count(0)>1:
                        continue
                rows.setdefault(mon,(i,r,t))
    return rows
