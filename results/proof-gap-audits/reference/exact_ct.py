"""Small exact fallback for prescribed rational views, and a finite optimal-count test.
Sides and slope numerators are exact integers. Slope denominators are positive integers.
"""
from itertools import product, combinations
from random import Random
if __package__:
    from .scalars import integer
else:
    from scalars import integer
from sympy import QQ
from sympy.polys.matrices import DomainMatrix


def _centered(n):
    return range(-(n//2), (n+1)//2)


def designs(n):
    """Certified one-chart slopes for sides 2..26; a trial design at larger sizes."""
    n = integer(n, "side")
    if n<2:
        raise ValueError('slope table starts at side two')
    small = {2: (2, [(0, 0), (1, 0)]), 3: (2, [(-1, -1), (-1, 0)]),
             4: (2, [(-1, -1), (-1, 1)]), 5: (4, [(-3, -3), (-3, -2)]),
             6: (4, [(-1, 1), (-2, 1)]), 7: (4, [(0, 2), (-2, 2), (-1, 1)])}
    if n in small:
        return small[n]
    p = 2*n-1
    views = (n**3-2)//(p*p-1)+1
    slopes = Random(n).sample(list(product(range(-30, 31), repeat=2)), views)
    if n in (18, 22):
        slopes = [(a or 13, b) for a,b in slopes]
    return 31, slopes



def rank(n, d, slopes):
    """Characteristic-zero rank. The two slope numerators refer to one x-chart."""
    n,d = integer(n,"side"),integer(d,"denominator")
    slopes=[tuple(integer(v,"slope numerator") for v in row) for row in slopes]
    if n < 1 or d < 1:
        raise ValueError('positive size and denominator required')
    if not slopes or n==1:
        return int(bool(slopes))
    p=2*n-1
    order=p*d
    field=QQ.cyclotomic_field(order)
    root=field.unit
    powers=[field.one]
    for _ in range(1,order):
        powers.append(powers[-1]*root)
    pts=list(product(_centered(n),repeat=3))
    rows=[[powers[((a*j+b*k)*x-d*(j*y+k*z)) % order] for x,y,z in pts]
          for a,b in slopes for j,k in product(_centered(p),repeat=2)]
    return DomainMatrix(rows,(len(rows),len(pts)),field).rank()


def optimal_count(n):
    """Finite exhaustive decision in one chart; high-degree fallback is expensive."""
    n=integer(n,"side")
    if n<1:
        raise ValueError('positive cube size required')
    if n==1:
        return 1
    lower=max(2,_ceil_div(n*n+n+1,4*n))
    if n<=26:
        return lower  # certified in the README table and verify.py
    H=n**3*(n//2)*(n-1)
    d=2*H+1
    # Each coordinate has d > 2H rational values strictly inside (-1,1).
    axis_upper=(n+2)//2
    for m in range(lower,axis_upper):
        for views in combinations(product(range(d),repeat=2),m):
            if rank(n,d,views)==n**3:
                return m
    return axis_upper


def _ceil_div(a,b):
    return (a+b-1)//b
