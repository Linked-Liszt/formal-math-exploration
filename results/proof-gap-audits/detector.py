"""Rank lower certificate from the physical detector matrix, at a cyclotomic place."""
from itertools import product
from reference.exact_ct import designs

import numpy as np
from flint import nmod_mat
from sympy import factorint, isprime, primitive_root


def grid(n):
    return range(-(n // 2), (n + 1) // 2)


def detector_rank(n, denominator, slopes):
    p = 2*n-1
    order = p*denominator
    prime = order+1
    while not isprime(prime):
        prime += order
    root = pow(int(primitive_root(prime)), (prime-1)//order, prime)
    assert pow(root,order,prime)==1
    assert all(pow(root,order//r,prime)!=1 for r in factorint(order))
    kernel = [sum(pow(root, t*k % order, prime) for k in grid(p))
              * pow(p, -1, prime) % prime for t in range(order)]
    tables = {}
    for slope in set(v for pair in slopes for v in pair):
        tables[slope] = np.array([[[kernel[(denominator*(c-y)+slope*x) % order]
                                   for y in grid(n)] for c in grid(p)] for x in grid(n)])
    matrix = nmod_mat(len(slopes)*p*p, n**3, prime)
    for i, (a,b) in enumerate(slopes):
        for u,v in product(range(p), repeat=2):
            row = tables[a][:,u,:,None]*tables[b][:,v,None,:] % prime
            for j,value in enumerate(row.flat):
                matrix[i*p*p+u*p+v,j] = int(value)
    return prime, matrix.rank()


if __name__ == '__main__':
    import sys
    for n in range(int(sys.argv[1]), int(sys.argv[2])+1):
        d, slopes = designs(n)
        print(n, d, slopes, detector_rank(n,d,slopes), flush=True)
