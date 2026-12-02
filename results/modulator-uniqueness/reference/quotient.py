"""Degree-by-degree quotient by the cubic minors, using only valid relations.
Grid sizes, support indices and Gaussian phase triples are integral.
"""
from .scalars import integer, _flag
import itertools
from flint import nmod_mat
from .certificates import factors,field_matrix,rational

def _combinations(k,d):
    return list(itertools.combinations_with_replacement(range(k),d))

def _compress(rows,p):
    """Return a quotient projection: each old coordinate is a column."""
    R,rank=nmod_mat(rows,p).rref()
    pivots=[next(j for j in range(R.ncols()) if R[i,j]) for i in range(rank)]
    free=[j for j in range(R.ncols()) if j not in pivots]
    projection=nmod_mat(len(free),R.ncols(),p)
    for i,k in enumerate(free):
        projection[i,k]=1
        for j,col in enumerate(pivots):
            projection[i,col]=-R[j,k]
    return projection

def hilbert(n,s,ph,shape=None,support=None,chirp=False):
    chirp = _flag(chirp, "chirp")
    n = integer(n, "n")
    s = integer(s, "s")
    p,A,B=factors(n,s,ph,shape,support,chirp=chirp)
    L=field_matrix([[a*b%p for a in u for b in v] for u,v in zip(A,B)],p)
    basis=[list(map(int,row)) for row in L.nullspace().to_Matrix().tolist()]
    k=len(basis)
    if not k:
        return [1,0]
    if k>13:
        return [1,k]
    pairs=_combinations(k,2)
    triples=_combinations(k,3)
    inds={m:i for i,m in enumerate(triples)}
    prod=[(a,b,c,inds[tuple(sorted((a,b,c)))]) for a,b,c in itertools.product(range(k),repeat=3)]
    rows=[]
    for rs in itertools.combinations(range(s),3):
        for cs in itertools.combinations(range(s),3):
            coeff=[0]*len(triples)
            for perm in itertools.permutations(cs):
                sign=(-1)**sum(a>b for a,b in itertools.combinations(perm,2))
                x,y,z=[r*s+c for r,c in zip(rs,perm)]
                for a,b,c,m in prod:
                    coeff[m]+=sign*basis[a][x]*basis[b][y]*basis[c][z]
            rows.append([int(v%p) for v in coeff])
    projection=_compress(rows,p)
    # mult[i] maps the chosen basis at degree d-1 to degree d.
    mult=[nmod_mat(projection.nrows(),len(pairs),
                   [int(projection[j,inds[tuple(sorted((i,)+m))]]) for j in range(projection.nrows()) for m in pairs],p)
          for i in range(k)]
    dims=[1,k,len(pairs),projection.nrows()]
    while dims[-1] and len(dims)<10:
        d=mult[0].nrows()
        if k*d>1400 or k<2:
            break
        relations=[]
        for i,j in itertools.combinations(range(k),2):
            for t in range(mult[0].ncols()):
                row=[0]*(k*d)
                for b in range(d):
                    row[i*d+b]=int(mult[j][b,t])
                    row[j*d+b]=-int(mult[i][b,t])
                relations.append(row)
        projection=_compress(relations,p)
        new=projection.nrows()
        dims.append(new)
        mult=[nmod_mat(new,d,[int(projection[t,i*d+b]) for t in range(new) for b in range(d)],p) for i in range(k)]
    return dims

FIVE_T = [33, 6, -23, -7, -26, -56, 96, 80, 80, 38, 69, -29, -72, -94, -37, -2, 91, 7, -36, 28, -19, 63, 75, 85, 2]
