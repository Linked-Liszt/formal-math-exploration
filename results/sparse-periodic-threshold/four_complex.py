"""Period-independent directed edge-pattern certificates on four vertices."""
from itertools import product
from functools import cache
from random import Random
from four_sites import alg, edges, canon, unlabelled, motions, forced_diameters


@cache
def oriented(a,half,source):
    if forced_diameters(a)-{half}:
        return []
    free=[]
    for j,c in enumerate(a):
        if c!=half and (not source or c in a[:j]):
            free.append(j)
    out=set()
    for mask in product((1,-1),repeat=len(free)):
        signs=dict(zip(free,mask))
        v=tuple((label+1)*signs.get(i,1) for i,label in enumerate(a))
        if not source and free and v[free[0]]<0:
            continue
        mat=signed_matrix(v,half)
        if any(len(set(row))<4 for row in mat):
            continue
        # The antipode is unique; any two edges involving it have no shared endpoint.
        out.add(v)
    return sorted(out)


@cache
def signed_matrix(v,half):
    mat=[[0]*4 for _ in range(4)]
    for (i,j),d in zip(edges,v):
        mat[i][j]=d
        mat[j][i]=d if abs(d)==half+1 else -d
    return tuple(map(tuple,mat))


@cache
def data(v,half,p):
    m=signed_matrix(v,half)
    h=sorted({d for row in m for d in row})
    bins=[[(i,j) for i in range(4) for j in range(4) if m[i][j]==d] for d in h]
    rng=Random(28891)
    x,z=([rng.randrange(1,p) for _ in range(4)] for _ in range(2))
    deriv=[]
    for term in bins:
        row=[0]*8
        for i,j in term:
            row[i]+=z[j]
            row[j+4]+=x[i]
        deriv.append(row)
    normals=alg.null(zip(*deriv),len(h))
    values=alg.bilinear(bins,x,z)
    assert values[h.index(0)]  # segre_bound wants zero lag first
    ordered=[h.index(0)]+[j for j,d in enumerate(h) if d]
    return (len(h)-len(normals),h,normals,[bins[j] for j in ordered],
            [values[j] for j in ordered])


def bound(v,w,half,c,p):
    rank,h,ns,_,values=data(v,half,p)
    if rank!=7:
        return False
    m=signed_matrix(w,half)
    left,right=[],[]
    for vec in ns:
        hmap=dict(zip(h,vec))
        mat=[[hmap[d] for d in row] for row in m]
        left.extend(zip(*mat))
        right.extend(mat)
    U,V=alg.null(left,4),alg.null(right,4)
    if not U or not V:
        return True
    if c and len(U)==len(V)==1:
        return True
    return alg.segre_bound(data(w,half,p)[3],U,V,values,c)


def census(p):
    alg.P=p
    residual=[]
    for r in (4,5,6):
        shapes=sorted({canon(a) for a in product(range(r),repeat=6) if len(set(a))==r})
        sources=sorted({canon(unlabelled(a)) for a in shapes})
        tested=0
        for a in sources:
            for half in range(-1,r):
                for v in oriented(a,half,True):
                    c=sum(tuple(a[i] for i in m)==a for m in motions)
                    if not bound(v,v,half,c,p):
                        residual.append((v,v,half))
                    for b in shapes:
                        if b==a:
                            continue
                        for w in oriented(b,half,False):
                            tested+=1
                            if bound(v,w,half,0,p) or bound(w,v,half,0,p):
                                continue
                            residual.append((v,w,half))
        print(p,r,'cross tests',tested,'remaining cumulative',len(residual),flush=True)
    return residual


if __name__=='__main__':
    r=census(65537)
    assert r==census(1000003)
    assert not r
