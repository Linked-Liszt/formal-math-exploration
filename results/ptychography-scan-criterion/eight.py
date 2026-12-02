"""Quartic duals and contraction compatibility for shifts 0,1,4,5 on eight sites."""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement, product
import numpy as np
from flint import nmod_mat
from certificate import WINDOW, P, ROOT_I
from slices import successor_vanishes

N = 8
GROUP = list(product(range(8), range(2)))
V = range(32)
WEIGHTS = [g for g in GROUP for _ in range(2)]


def sub(g,h):
    return ((g[0]-h[0]) % 8, (g[1]-h[1]) % 2)


def grade(mon):
    return (sum(i//4 for i in mon) % 8, sum(WEIGHTS[i][1] for i in mon) % 2)


def forms(window):
    left = [(a-ROOT_I*b) % P for a,b in window]
    right = [(a+ROOT_I*b) % P for a,b in window]
    entries = defaultdict(list)
    for index,(lag,b) in enumerate(GROUP):
        phase = [(-1)**(b*(j//4)) for j in range(N)]
        rows = [[sum(left[(j+lag-s)%N]*right[(j-s)%N]*phase[j] for j in (k,k+4)) % P
                 for k in range(4)] for s in (0,1)]
        reduced,rank = nmod_mat(rows,P).rref()
        if rank != 2:
            raise ValueError("expected two independent constraints in each character")
        piv = [next(k for k in range(4) if reduced[i,k]) for i in range(2)]
        for t,free in enumerate(sorted(set(range(4))-set(piv))):
            coeff = [0]*4
            coeff[free] = 1
            for i,k in enumerate(piv):
                coeff[k] = -int(reduced[i,free])
            for j in range(N):
                c = (phase[j]*coeff[j%4]) % P
                if c:
                    entries[(j+lag)%N,j].append((2*index+t,c))
    # Independently put each basis matrix through all four original lag rows.
    for lag in range(N):
        for shift in (0,1,4,5):
            residual = [0]*32
            for j in range(N):
                for var,c in entries[(j+lag)%N,j]:
                    residual[var] += c*left[(j+lag-shift)%N]*right[(j-shift)%N]
            if any(v % P for v in residual):
                raise ArithmeticError("incorrect kernel parametrization")
    return entries


def tables(degree):
    blocks = {g:{} for g in GROUP}
    for mon in combinations_with_replacement(V,degree):
        block = blocks[grade(mon)]
        block[mon] = len(block)
    return blocks


def projected_cubics(entries):
    out = defaultdict(list)
    seen = set()
    # Only one minor per orbit of simultaneous row/column translations by four.
    for rows,cols in product(combinations(range(N),3),repeat=2):
        label = rows,cols
        if label in seen:
            continue
        for s in (0,4):
            seen.add(tuple(tuple(sorted((i+s)%N for i in t)) for t in label))
        terms = minor(rows,cols,entries)
        parts = defaultdict(dict)
        for m,c in terms.items():
            parts[grade(m)][m] = c
        for g,f in parts.items():
            out[g].append(f)
    return out


def minor(rows,cols,entries):
    from itertools import permutations
    coeff = defaultdict(int)
    for perm in permutations(cols):
        sign = (-1)**sum(a>b for a,b in combinations(perm,2))
        for (u,a),(v,b),(w,c) in product(*(entries[key] for key in zip(rows,perm))):
            coeff[tuple(sorted((u,v,w)))] += sign*a*b*c
    return {m:c%P for m,c in coeff.items() if c%P}


def dual_quartics(g,cols,cubics):
    pairs = [(v,f) for v in V for f in cubics[sub(g,WEIGHTS[v])]]
    matrix = nmod_mat(len(pairs),len(cols),P)
    for i,(v,f) in enumerate(pairs):
        for mon,c in f.items():
            matrix[i,cols[tuple(sorted((*mon,v)))]] = c
    null,dim = matrix.nullspace()
    print("quartic dual",g,dim,flush=True)
    return np.array([[int(null[j,k]) for k in range(dim)] for j in range(len(cols))],
                    dtype=np.uint8)


def check(*, window=WINDOW):
    quartics,cubes = tables(4),tables(3)
    cubics = projected_cubics(forms(window))
    duals = {g:dual_quartics(g,quartics[g],cubics) for g in GROUP}
    first = [0,5,10,15,16,21,26,31,3,22,11,18]
    return successor_vanishes(duals,quartics,cubes,WEIGHTS,sub,first)


if __name__ == "__main__":
    if not check():
        raise ArithmeticError("incomplete certificate")
