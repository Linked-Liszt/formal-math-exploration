"""Exact table-constraint CNFs for the high-uniformity projection alternatives.

A node denotes a joint suffix of profile coefficients. Its extensions are
computed by modular Gaussian elimination before exploring any lower degree.
The CNF asks for a path from the root to an admissible constant tuple.
"""
import argparse
from collections import defaultdict
from functools import cache
from itertools import product
from math import comb
from pathlib import Path
import json, lzma, subprocess
import numpy as np
from pysat.formula import CNF
from certify import LOGS, SCRATCH, digest
from census import GRID, P, translate_key, stabilizer
from profiles import masks

HERE=Path(__file__).resolve().parent

@cache
def inverse(matrix):
    a=np.array(matrix,dtype=int)
    n=len(a)
    aug=np.column_stack((a,np.eye(n,dtype=int)))
    for i in range(n):
        k=next(k for k in range(i,n) if aug[k,i]%P)
        aug[[i,k]]=aug[[k,i]]
        aug[i]=aug[i]*pow(int(aug[i,i])%P,-1,P)%P
        for k in range(n):
            if k!=i:
                aug[k]=(aug[k]-aug[k,i]*aug[i])%P
    return aug[:,n:]

@cache
def catalogue(d,h,m):
    V=np.array([[pow(t,j,P) for j in range(d+1)] for t in range(P)])
    interp=inverse(tuple(map(tuple,V[:d+1].tolist()))).T
    rows=[]
    for start in range(0,(h+1)**(d+1),32768):
        nums=np.arange(start,min(start+32768,(h+1)**(d+1)))
        first=np.column_stack([nums//(h+1)**i%(h+1) for i in range(d+1)])
        co=first@interp % P
        evaluated=co@V.T % P
        sel=(evaluated.max(1)<=h)&(evaluated.max(1)>m)&(evaluated.sum(1)==m*P)
        for c,v in zip(co[sel],evaluated[sel]):
            rows.append((tuple(map(int,c)),tuple(map(int,v))))
    return rows

def grid_from_rows(slopes,rows,m):
    vals=[sum(row[1][(y-s*x)%P] for s,row in zip(slopes,rows))-m*(len(rows)-1) for x,y in GRID]
    if any(v%P or not 0<=v<=m*P for v in vals): return None
    return bytes(v//P for v in vals)

def images(mask):
    if tuple(mask)!=(0,1,2,3,4,5,6,13): return set()
    # Use the explicit six quartics in verify.py, independent of census output.
    coeffs=[(7,0,0,0,11),(5,0,12,0,10),(3,0,5,0,6),
            (3,0,4,0,7),(7,0,7,0,3),(3,0,11,0,2)]
    rows=[(c,[sum(a*t**i for i,a in enumerate(c))%P for t in range(P)]) for c in coeffs]
    grid=grid_from_rows(range(7,13),rows,3)
    return {translate_key(bytes(grid[((a*x+b*y)%P)*P+(c*x+d*y)%P] for x,y in GRID))
            for a,b,c,d in stabilizer(mask)}

def table_cnf(mask,h,m,forbidden,pinned=None):
    slopes=[s for s in range(P) if s not in mask]
    L=len(slopes)
    d=L-2
    if pinned is None:
        rows=catalogue(d,h,m)
        fixed=[row for row in rows if all(row[1]<=row[1][i:]+row[1][:i] for i in range(1,P))]
        domains=[fixed,fixed]+[rows]*(L-2)
    else:
        domains=[[r] for r in pinned]
    f=CNF()
    next_id=0
    models=0
    def fresh():
        nonlocal next_id
        next_id+=1
        return next_id
    @cache
    def solutions(j,free,pivot):
        rows=[[pow(slopes[i],r,P) for i in range(L)] for r in range(j+1)]
        a=tuple(tuple(row[i] for i in pivot) for row in rows)
        b=np.array([[row[i] for i in free] for row in rows],dtype=int)
        return ((-inverse(a)@b)%P).tolist()
    def extend(j,domains):
        nonlocal models
        node=fresh()
        children=[]
        if j==0:
            for selected in product(*domains):
                leaf=fresh()
                children.append(leaf)
                grid=grid_from_rows(slopes,selected,m)
                if grid is None:
                    f.append([-leaf])
                else:
                    models+=1
                    if translate_key(grid) in forbidden: f.append([-leaf])
        else:
            groups=[]
            for ds in domains:
                g=defaultdict(list)
                for row in ds: g[row[0][j]].append(row)
                groups.append(g)
            order=sorted(range(L),key=lambda i:len(groups[i]))
            free,pivot=tuple(order[:L-j-1]),tuple(order[L-j-1:])
            mat=solutions(j,free,pivot)
            for vals in product(*(groups[i] for i in free)):
                determined=[sum(a*b for a,b in zip(row,vals))%P for row in mat]
                if all(v in groups[i] for i,v in zip(pivot,determined)):
                    coeff=dict(zip(free,vals))
                    coeff.update(zip(pivot,determined))
                    children.append(extend(j-1,[g[coeff[i]] for i,g in enumerate(groups)]))
        f.append([-node]+children)
        return node
    f.append([extend(d,domains)])
    return f,models

def positive(multiplier=1):
    # Adapted from crosscheck/controls.py: discover a translate of the planted
    # graph after the catalogue and both least-rotation filters have run.
    pts={(x,multiplier*pow(x,7,P)%P) for x in range(P)}
    profiles=[[sum((y-s*x)%P==t for x,y in pts) for t in range(P)]
              for s in range(P)]
    mask=[s for s,row in enumerate(profiles) if max(row)==1]+[P]
    target=translate_key(bytes(int(q in pts) for q in GRID))

    class OtherGrids:
        def __contains__(self, key):
            return key != target

    f,n=table_cnf(mask,max(map(max,profiles)),1,OtherGrids())
    path=SCRATCH/'profile-positive.cnf'
    f.to_file(path)
    if n < 1 or any(subprocess.run([solver,'-q',path],capture_output=True).returncode!=10
                    for solver in ('kissat','cadical')):
        raise ValueError('spectral graph rejected')
    print('Projected spectral graph SAT',flush=True)

def certify(mask,h,regenerate):
    bits=sum(1<<s for s in mask)
    name=f'profiles-{h}-{bits}'
    path=SCRATCH/(name+'.cnf')
    proof=SCRATCH/(name+'.drat')
    archive=LOGS/(name+'.xz')
    manifest=LOGS/(name+'.json')
    cnf,n=table_cnf(mask,h,3,images(mask))
    cnf.to_file(path)
    if regenerate:
        if subprocess.run(['kissat','-q',path,proof],capture_output=True).returncode!=20:
            raise ValueError('unlisted projected grid')
    else:proof.write_bytes(lzma.decompress(archive.read_bytes()))
    check=subprocess.run(['drat-trim',path,proof],capture_output=True)
    if b's VERIFIED' not in check.stdout.splitlines():raise ValueError(check.stdout[-300:])
    if subprocess.run(['cadical','-q',path],capture_output=True).returncode!=20:
        raise ValueError('second solver disagrees')
    row=[list(mask),h,n,cnf.nv,len(cnf.clauses),digest(path),digest(proof),'s VERIFIED','CaDiCaL UNSAT']
    if regenerate and not archive.exists():
        archive.write_bytes(lzma.compress(proof.read_bytes()))
        manifest.write_text(json.dumps(row)+'\n')
    if row!=json.loads(manifest.read_text()): raise ValueError('manifest mismatch')
    print(name,n,cnf.nv,'checked',flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--regenerate',action='store_true')
    args=ap.parse_args()
    SCRATCH.mkdir(parents=True,exist_ok=True)
    positive()
    for k,h in ((8,9),(7,7)):
        for mask in masks(P,k):
            certify(mask,h,args.regenerate)
