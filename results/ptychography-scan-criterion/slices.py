"""Exact compatibility tests on homogeneous polynomial coefficient functionals."""
from itertools import combinations
import numpy as np
from flint import nmod_mat
from certificate import P


def compatibility(g,vs,duals,monomials,lower,weights,sub):
    """A higher-degree functional restricts to compatible slices in the given duals."""
    dims = [duals[sub(g,weights[v])].shape[1] for v in vs]
    offsets = np.cumsum([0]+dims).tolist()
    blocks = []
    for i,j in combinations(range(len(vs)),2):
        u,v = vs[i],vs[j]
        gu,gv = sub(g,weights[u]),sub(g,weights[v])
        mons = list(lower[sub(gu,weights[v])])[:165]
        rows = np.zeros((len(mons),offsets[-1]),dtype=np.uint8)
        rows[:,offsets[i]:offsets[i+1]] = duals[gu][
            [monomials[gu][tuple(sorted((*m,v)))] for m in mons]]
        rows[:,offsets[j]:offsets[j+1]] = (P-duals[gv][
            [monomials[gv][tuple(sorted((*m,u)))] for m in mons]]) % P
        blocks.append(rows)
    data = np.concatenate(blocks)
    rank = nmod_mat(data.shape[0], data.shape[1], data.ravel().tolist(),P).rank()
    print("compatibility",g,vs,rank,offsets[-1],flush=True)
    return rank == offsets[-1]


def successor_vanishes(duals,monomials,lower,weights,sub,first):
    for g in duals:
        # Prove selected slices zero together. Every other slice must vanish
        # if contraction by these same variables has trivial common kernel.
        if not compatibility(g,first,duals,monomials,lower,weights,sub):
            return False
        for u in set(range(len(weights)))-set(first):
            gu = sub(g,weights[u])
            indices = [j for m,j in monomials[gu].items() if any(v in m for v in first)]
            a = duals[gu][indices]
            if nmod_mat(a.shape[0],a.shape[1],a.ravel().tolist(),P).rank() != a.shape[1]:
                return False
    return True
