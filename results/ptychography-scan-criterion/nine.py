"""Degree-four test on nine sites for five scans, via cubic duals."""
from itertools import combinations_with_replacement
import numpy as np
from flint import nmod_mat
from certificate import kernel, cubic_minors, P
from slices import successor_vanishes


def check(window,scans):
    n = len(window)
    weights,forms = kernel(window,scans)
    def grade(m):
        return sum(weights[j] for j in m)%n

    def table(degree):
        blocks = {g:{} for g in range(n)}
        for mon in combinations_with_replacement(range(len(weights)),degree):
            block = blocks[grade(mon)]
            block[mon] = len(block)
        return blocks

    cubes = table(3)
    polys = {g:[] for g in range(n)}
    for f in cubic_minors(n,forms):
        if f:
            polys[grade(next(iter(f)))].append(f)
    duals = {}
    for g,cols in cubes.items():
        mat = nmod_mat(len(polys[g]),len(cols),P)
        for i,f in enumerate(polys[g]):
            for m,c in f.items():
                mat[i,cols[m]] = c
        basis,d = mat.nullspace()
        duals[g] = np.array([[int(basis[j,k]) for k in range(d)] for j in range(len(cols))],
                            dtype=np.uint8)
    first = [0,5,10,15,16,21,26,31,32,3,22,11]
    return successor_vanishes(duals,cubes,table(2),weights,lambda g,h:(g-h)%n,first)
