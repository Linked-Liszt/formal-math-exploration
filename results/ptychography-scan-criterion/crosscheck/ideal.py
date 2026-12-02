"""Independent detector-row and determinantal certificate. Run from repo root.
The NTL helper takes byte-packed rows. FLINT handles polynomials and auxiliary kernels.
Optional arguments: seven, five, four, control, allseven (also check every translate). Per-design/grade progress in scratch.
"""
import itertools as it
from collections import defaultdict
from pathlib import Path
import subprocess
import sys
import numpy as np
from flint import nmod_mat, nmod_mpoly_ctx

P = 113
scratch = Path(".scratch/ptychography-scan-criterion-referee")
probe = ((1,0),(1,-1),(2,1),(0,-1),(-1,-2),(1,2),(2,-3),(3,1))


def root(n):
    return next(a for a in range(2,P) if pow(a,n,P)==1 and
                all(pow(a,k,P)!=1 for k in range(1,n)))


def rank(rows):
    nr,nc = rows.shape
    return int(subprocess.check_output([scratch/"rank",str(P),str(nr),str(nc)],
                                        input=rows.tobytes()))


def kernel(rows):
    basis, dim = nmod_mat(rows,P).nullspace()
    return np.array([[int(basis[i,j]) for j in range(dim)]
                     for i in range(len(rows[0]))], dtype=np.uint8)


def build(n, shifts, parity, window):
    ii, z = root(4), root(n)
    amp = [[(a-b*ii)*pow(z,-k*j,P)%P for j in range(n)
            for a,b in [window[(j-s)%n]]] for s,k in it.product(shifts,range(n))]
    adj = [[(a+b*ii)*pow(z,k*j,P)%P for j in range(n)
            for a,b in [window[(j-s)%n]]] for s,k in it.product(shifts,range(n))]
    basis, grades = [], []
    length = n//parity
    for lag, sign in it.product(range(n),range(parity)):
        A = [[sum((-1)**(r*sign)*left[(j+r*length+lag)%n]*right[j+r*length]
                  for r in range(parity))%P for j in range(length)]
             for left,right in zip(amp,adj)]
        B = kernel(A)
        assert B.shape[1] == (n-len(shifts))//parity
        for v in B.T:
            M = np.zeros((n,n),int)
            for j in range(n):
                M[(j+lag)%n,j] = int(v[j%length])*(-1)**(sign*(j//length))
            basis.append(M)
            grades.append((lag,sign))
    ctx = nmod_mpoly_ctx.get(tuple("v"+str(j) for j in range(len(basis))),P)
    X = ctx.gens()
    H = [[sum((int(M[i,j])*x for M,x in zip(basis,X)),ctx.constant(0))
          for j in range(n)] for i in range(n)]
    return H,grades


def certify(n, shifts, parity, order, window=probe):
    H, weights = build(n,shifts,parity,window)
    variables = range(len(weights))
    def degree(m):
        return (sum(weights[i][0] for i in m)%n, sum(weights[i][1] for i in m)%parity)
    def sub(g,h):
        return ((g[0]-h[0])%n,(g[1]-h[1])%parity)
    def table(d):
        out = defaultdict(dict)
        for m in it.combinations_with_replacement(variables,d):
            block = out[degree(m)]
            block[m] = len(block)
        return out

    polys = defaultdict(list)
    triples = list(it.combinations(range(n),3))
    for (a,b,c),cols in it.product(triples,repeat=2):
        if parity==2 and (a,b,c)>tuple(sorted((i+4)%8 for i in (a,b,c))):
            continue
        det = sum(H[a][cols[r]]*(H[b][cols[(r+1)%3]]*H[c][cols[(r+2)%3]]-
                                H[b][cols[(r+2)%3]]*H[c][cols[(r+1)%3]]) for r in range(3))
        pieces = defaultdict(list)
        for exp,coef in det.terms():
            m = tuple(i for i,e in enumerate(exp) for _ in range(e))
            pieces[degree(m)].append((m,int(coef)))
        for g,f in pieces.items():
            polys[g].append(f)

    d = min(order,4)
    mon = table(d)
    dual = {}
    for g,slots in mon.items():
        rows = [(m,f) for m in it.combinations_with_replacement(variables,d-3)
                for f in polys[sub(g,degree(m))]]
        A = np.zeros((len(rows),len(slots)),dtype=np.uint8)
        for i,(m,f) in enumerate(rows):
            for term,c in f:
                A[i,slots[tuple(sorted(m+term))]]=c
        if order==d:
            r = rank(A)
            if r != len(slots):
                print("defect",g,r,len(slots),flush=True)
                return False
        else:
            dual[g] = kernel(A.tolist())
    if d==order:
        return True
    # Successive contractions of a putative quintic functional commute. Test
    # all pair contractions within a set, then propagate to remaining variables.
    chosen = (1,4,9,12,17,20,25,28,2,7,14,23)
    cubes = table(3)
    for g in mon:
        file = scratch/f"quintic113-{g[0]}-{g[1]}.ok"
        if file.exists():
            continue
        grades = [sub(g,weights[i]) for i in chosen]
        offsets = np.cumsum([0]+[dual[h].shape[1] for h in grades])
        pieces = []
        for i,j in it.combinations(range(len(chosen)),2):
            u,v = chosen[i],chosen[j]
            h,k = grades[i],grades[j]
            # Spread the equations across the monomial ordering.
            labels = list(cubes[sub(h,weights[v])])[::2]
            A = np.zeros((len(labels),offsets[-1]),dtype=np.uint8)
            for idx,var,deg,sign in [(i,v,h,1),(j,u,k,-1)]:
                ix = [mon[deg][tuple(sorted(m+(var,)))] for m in labels]
                vals = dual[deg][ix].astype(int)
                A[:,offsets[idx]:offsets[idx+1]] = sign*vals%P
            pieces.append(A)
        r = rank(np.vstack(pieces))
        assert r==offsets[-1], (g,r,offsets[-1])
        for var in set(variables)-set(chosen):
            h = sub(g,weights[var])
            ix = [i for m,i in mon[h].items() if set(chosen).intersection(m)]
            assert rank(dual[h][ix])==dual[h].shape[1]
        file.write_text(str(r))
        print("quintic",g,r,flush=True)
    return True


if __name__=="__main__":
    jobs = set(sys.argv[1:] or ["seven","five","four","control"])
    for name,n,k,p,d in [("seven",7,4,1,4),("five",8,5,1,3),("four",8,4,2,5)]:
        if name not in jobs:
            continue
        seen = set()
        for t in it.combinations(range(n),k):
            if name=="four" and t!=(0,1,4,5):
                continue
            if t in seen:
                continue
            orbit = {tuple(sorted((s+j)%n for s in t)) for j in range(n)}
            seen.update(orbit)
            marker = scratch/f"{name}-113-{t}.ok"
            if not marker.exists():
                assert certify(n,t,p,d), (n,t)
                marker.touch()
            print(name,t,len(orbit),flush=True)
        if name!="four":
            assert seen==set(it.combinations(range(n),k))
    if "allseven" in jobs:
        for t in it.combinations(range(7),4):
            marker = scratch/f"seven-113-{t}.ok"
            if not marker.exists():
                assert certify(7,t,1,4), t
                marker.touch()
            print("individual seven",t,flush=True)
    if "control" in jobs:
        # At width four on seven sites, removing start 4 hides the pair 4,0.
        bad = probe[:4] + ((0,0),)*3
        assert not certify(7,(0,1,2,3),1,4,bad)
