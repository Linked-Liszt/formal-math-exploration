"""Direct Fourier rows and polarized determinants over F_61. Requires numpy.
Small int64 residues, reduced before each elimination step.
"""
from itertools import combinations, combinations_with_replacement
import numpy as np

P = 61
generator = 2
assert len({pow(generator,j,P) for j in range(P-1)}) == P-1

def eliminate(rows):
    M = rows.copy() % P
    pivots = []
    for col in range(M.shape[1]):
        r = len(pivots)
        hits = np.flatnonzero(M[r:,col])
        if not len(hits):
            continue
        i = r + hits[0]
        M[[r,i]] = M[[i,r]]
        row = M[r]*pow(int(M[r,col]),-1,P) % P
        M = (M - M[:,col,None]*row) % P
        M[r] = row
        pivots.append(col)
    return M,pivots

def kernel(rows):
    R,piv = eliminate(rows)
    assert len(piv) == len(rows)
    free = sorted(set(range(R.shape[1]))-set(piv))
    K = np.zeros((R.shape[1],len(free)),dtype=np.int64)
    K[free] = np.eye(len(free),dtype=np.int64)
    K[piv] = -R[:,free]
    assert not (rows@K % P).any()
    return K.T

def check(n):
    probe = [(1,0),(1,1),(2,-1),(0,1),(-1,2),(1,-2)][:n]
    I = pow(generator,15,P)
    w = pow(generator,60//n,P)
    rows = []
    for s in range(4):
        for k in range(n):
            forward,back = [],[]
            for j in range(n):
                a,b = probe[(j-s)%n]
                forward.append((a+b*I)*pow(w,-k*j,P)%P)
                back.append((a-b*I)*pow(w,k*j,P)%P)
            rows.append(np.outer(forward,back).ravel())
    B = kernel(np.array(rows)).reshape(-1,n,n)
    triples = np.array(list(combinations(range(n),3)))
    def dets(M):
        T = M[triples[:,None,:,None],triples[None,:,None,:]]
        u,v,w = (T[...,j,:] for j in range(3))
        return (u*np.cross(v,w)).sum(axis=-1).ravel()%P
    cols = []
    for i,j,k in combinations_with_replacement(range(len(B)),3):
        a,b,c = B[i],B[j],B[k]
        mixed = (dets(a+b+c)-dets(a+b)-dets(b+c)-dets(a+c)
                 +dets(a)+dets(b)+dets(c))
        cols.append(mixed%P)
    R,piv = eliminate(np.array(cols).T)
    assert len(piv) == len(cols)
    print(n,'measurement rank',len(rows),'kernel dimension',len(B),
          'polarized determinant table',R.shape,'rank',len(piv))

if __name__ == '__main__':
    for n in (5,6):
        check(n)
