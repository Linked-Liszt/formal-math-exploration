"""Integer polynomials in ascending degree, evaluated at a primitive root."""
from functools import cache
from itertools import combinations

def divmod_monic(poly, divisor):
    a = list(poly)
    quotient = [0]*max(0,len(a)-len(divisor)+1)
    while a and len(a)>=len(divisor):
        k = len(a)-len(divisor)
        quotient[k] = a[-1]
        for j,c in enumerate(divisor):
            a[k+j] -= quotient[k]*c
        a.pop()
    return quotient,a

@cache
def cyclotomic(n):
    p = [-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d==0:
            p,r = divmod_monic(p,cyclotomic(d))
            assert not any(r)
    return tuple(p)

def determinant(n,rows,columns):
    """Subset DP for signed permutation expansion; exponents taken modulo n."""
    states = {0:[1]+[0]*(n-1)}
    for i in rows:
        nxt = {}
        for mask,poly in states.items():
            for j,k in enumerate(columns):
                if mask >> j & 1:
                    continue
                sign = (-1)**((mask>>(j+1)).bit_count())
                dest = nxt.setdefault(mask | 1<<j,[0]*n)
                for l,c in enumerate(poly):
                    dest[(l+i*k)%n] += sign*c
        states = nxt
    return next(iter(states.values()))

def principal_zero(n,indices):
    return not any(divmod_monic(determinant(n,indices,indices),cyclotomic(n))[1])
