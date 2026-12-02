from itertools import combinations,product
from collections import Counter
from math import comb
import numpy as np

def directions(p,d):
    return np.array([(0,)*i+(1,)+t for i in range(d) for t in product(range(p),repeat=d-i-1)])
def direction(x,p):
    return tuple(x*pow(int(next(v for v in x if v)),-1,p)%p)
def examined(p,E,B):
    E=np.array(E)%p
    B=np.array(B)%p
    assert len(set(map(tuple,E)))==len(E)==len(set(map(tuple,B)))==len(B)
    for X,Y in ((E,B),(B,E)):
        normals=directions(p,X.shape[1])
        uniform=set()
        for v,values in zip(normals,(normals@X.T)%p):
            if np.all(np.bincount(values,minlength=p)==len(X)//p):
                uniform.add(tuple(v))
                assert all(sum(pow(int(t),j,p) for t in values)%p==0 for j in range(1,p-1))
        diffs={direction((a-b)%p,p) for a,b in combinations(Y,2)}
        if not diffs<=uniform:
            return False
        if X.shape[1]==3:
            # Fourier support, incidence, and complete counts on every line through origin.
            incidence(p,X,normals)
    return True
def incidence(p,X,normals):
    pro=(normals@X.T)%p
    counts=np.array([np.bincount(v,minlength=p) for v in pro])
    uniform=(counts==len(X)//p).all(axis=1)
    H=int(counts.max())
    for v in normals:
        pencil=(normals@v)%p==0
        pair=normals[pencil][:2]
        lab=pair@X.T%p
        fibers=np.bincount(p*lab[0]+lab[1],minlength=p*p)
        # Count incidences at all p^2 lines in this direction.
        first=next(i for i in range(3) if v[i])
        reps=np.zeros((p*p,3),dtype=int)
        reps[:,[i for i in range(3) if i!=first]]=list(product(range(p),repeat=2))
        ids=(reps@pair.T)%p
        a=fibers[p*ids[:,0]+ids[:,1]]
        which=(normals[pencil]@reps.T)%p
        assert np.all(counts[pencil][np.arange(p+1)[:,None],which].sum(axis=0)==len(X)+p*a)
        k=uniform[pencil].sum()
        assert np.all(len(X)+p*a<=k*(len(X)//p)+(p+1-k)*H)
    assert sum(int(t)*(int(t)-1)//2 for t in counts.flat)==(p+1)*comb(len(X),2)
def main():
    rng=np.random.default_rng(20261130)
    for p in (5,7,11,13):
        field=range(p)
        line=[(x,0,0) for x in field]
        plane=[(x,y,0) for x,y in product(field,repeat=2)]
        for X in [line,[(x,x*x,0) for x in field],[(x,x*x,x**3) for x in field]]:
            assert examined(p,X,line)
        for X in [plane,[(x,y,x*y) for x,y,_ in plane],[(x,y,x*x) for x,y,_ in plane]]:
            assert examined(p,X,plane)
        for m in (2,3,4,6,8,9):
            if not 1<m<p-1: continue
            # Random subsets of elliptic paraboloid, cap in 3-space: no affine lines.
            nonsquare=next(a for a in field if a and pow(a,(p-1)//2,p)==p-1)
            sites=np.array([(x,y,(x*x-nonsquare*y*y)%p) for x,y,_ in plane])
            ns=directions(p,3)
            if p==13:
                # Hit every overfull conic first. Then ANY subset of the
                # remaining elliptic paraboloid satisfies both local bounds.
                longplanes=[]
                for proj in (ns@sites.T)%p:
                    for t,n in enumerate(np.bincount(proj,minlength=p)):
                        if n>p:longplanes.append(set(np.where(proj==t)[0]))
                keep=set(range(len(sites)))
                while longplanes:
                    freq=Counter(i for line in longplanes for i in line)
                    maximum=max(freq.values())
                    x=int(rng.choice([i for i in sorted(freq) if freq[i]==maximum]))
                    keep.remove(x)
                    longplanes=[line for line in longplanes if x not in line]
                sites=sites[sorted(keep)]
                assert len(sites)>=p*m
            accepted=0
            for trial in range(3):
                X=sites[rng.choice(len(sites),m*p,replace=False)]
                # Discard if any plane section has p+1 (a whole conic).
                ns=directions(p,3)
                if max(np.bincount(q,minlength=p).max() for q in ns@X.T%p)<=p:
                    incidence(p,X,ns)
                    accepted+=1
            if p==13:
                assert accepted==3
                print("random bounded sets",p,m,accepted)
        # Explicit triangular Boolean quotient at the half multiplier.
        tri=[(x,y) for x,y in product(field,repeat=2) if x+y>=p]
        profiles=[np.bincount((np.array(tri)@v)%p,minlength=p) for v in directions(p,2)]
        assert sum(len(set(g))==1 for g in profiles)==p-2
        assert all(len(set(g)) in (1,p) for g in profiles)
        print('graph, incidence, triangular tests',p)
    p=13
    n=2
    E=[(k*k,k,k,-1) for k in range(p)]+[(n*k*k,n*k,k,-n) for k in range(p)]
    B=[(0,2*k,0,k*k) for k in range(p)]+[(1,0,-2*n*k,n*k*k) for k in range(p)]
    assert examined(p,E,B)
    B[0]=(0,1,1,1)
    assert not examined(p,E,B)
    assert examined(p,[(x,y,x*y,x*x+y) for x,y in product(range(p),repeat=2)],
                    [(x,y,0,0) for x,y in product(range(p),repeat=2)])
if __name__=='__main__':
    main()
