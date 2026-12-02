"""Full Fourier detector rank. Read only the numerical designs from NOTES.md."""
from ast import literal_eval
from itertools import product
from pathlib import Path
import sys
import numpy as np
from flint import nmod_mat
from sympy import isprime, n_order, primitive_root


def measurements(n, denominator, angles, prime):
    p = 2*n - 1
    period = p*denominator
    assert isprime(prime) and (prime-1) % period == 0
    root = pow(int(primitive_root(prime)), (prime-1)//period, prime)
    assert n_order(root, prime) == period
    roots = np.array([pow(root, i, prime) for i in range(period)])
    # Translate the voxel index set to 0..n-1: each row gains only a unit.
    x, y, z = np.indices((n,n,n)).reshape(3,-1)
    rows = nmod_mat(len(angles)*p*p, n**3, prime)
    for i, (a,b) in enumerate(angles):
        for h,(j,k) in enumerate(product(range(1-n,n),repeat=2)):
            powers = ((a*j+b*k)*x-denominator*(j*y+k*z)) % period
            for t, val in enumerate(roots[powers].tolist()):
                rows[i*p*p+h,t] = val
    return rows.rank()


def main(sizes):
    notes = (Path(__file__).resolve().parents[1]/'NOTES.md').read_text()
    for row in notes.splitlines():
        if not row.startswith('| ') or '[' not in row:
            continue
        n, d, slopes, q, _ = [s.strip() for s in row.strip('|').split('|')]
        n, d, q = map(int,(n,d,q))
        if n not in sizes:
            continue
        slopes = literal_eval(slopes)
        rank = measurements(n,d,slopes,q)
        print(n, q, rank, flush=True)
        assert rank == n**3
    assert measurements(3,2,[(0,0),(0,0)],11) == 9


if __name__ == '__main__':
    main(set(map(int,sys.argv[1:])) or {2,3,4,5,6,7,10,18,22,26})
