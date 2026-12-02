"""One row per affine class. Run with the repository tools environment."""
import argparse
import csv
import re
import sys
from functools import cache
from itertools import combinations
from math import gcd
from pathlib import Path
from random import Random

import numpy as np
from flint import nmod_mat
import sympy as sp
from reference.recovery import compressed_slice

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "sparse-periodic-phase-retrieval"
sys.path.insert(0, str(OLD / "crosscheck"))
import classify as real
import hermitian as comp


# Reuse the earlier normal solves, retrying points whose zero lag or
# Jacobian minor degenerates after reduction. The seed offsets never
# enter a proof: only successful exact minors do.
specializations={}
_original_real=real.normals.__wrapped__
_original_complex=comp.local.__wrapped__


@cache
def real_normals(n,s):
    for delta in (0,919,10311,778):
        real.Random=lambda seed: Random(seed+delta+specializations.get((n,s),0))
        try:
            return _original_real(n,s)
        except AssertionError:
            continue
        finally:
            real.Random=Random
    raise AssertionError("no full-rank real Jacobian")


@cache
def complex_normals(n,s):
    best=None
    for delta in (0,919,10311,778):
        comp.Random=lambda seed: Random(seed+delta+specializations.get((n,s),0))
        try:
            entry=_original_complex(n,s)
        except AssertionError:
            continue
        finally:
            comp.Random=Random
        if best is None or entry[0]>best[0]:
            best=entry
        if entry[0]==2*len(s)-1:
            break
    if best is None:
        raise ArithmeticError("all sampled powers vanished")
    return best


real.normals=real_normals
comp.local=complex_normals


@cache
def units(n):
    return tuple(i for i in range(1, n+1) if gcd(i,n)==1)


def orbit(n,s,affine):
    if not s:
        return [()]
    # A lexicographic minimum has its first element at zero.
    return [tuple(sorted((u*(i-j))%n for i in s)) for j in s
            for u in (units(n) if affine else (1,-1))]


def support_lists(n,k):
    # Generate each translation orbit once by deleting its images.
    if k>n//2:
        sites=set(range(n))
        return sorted(min(orbit(n,sites-set(t),False)) for t in support_lists(n,n-k))
    todo = set(combinations(range(n), k))
    dihedral = []
    while todo:
        s = todo.pop()
        dihedral.append(min(orbit(n,s,False)))
        for sign in (-1,1):
            for a in range(n):
                todo.discard(tuple(sorted((a+sign*i)%n for i in s)))
    return sorted(dihedral)


def old_table():
    table = {}
    for line in (OLD/'NOTES.md').read_text().splitlines():
        cols = line.split('|')
        if len(cols)!=6 or not cols[1].strip().isdigit():
            continue
        for sites,r,c in re.findall(r'\{([\d,]+)\} ([\w -]+) / ([\w -]+)',cols[4]):
            table[int(cols[1]),tuple(map(int,sites.split(',')))] = [r.strip(),c.strip()]
    return table


def regular(n,s,field):
    """Two exact full-rank real charts. Rational zero-DC midpoint."""
    k = len(s)
    edges = real.bins(n,s)
    rng = Random(3812)
    for _ in range(4):
        u = [rng.randrange(2,99) for _ in s[:-1]]
        u.append(-sum(u))
        jac = lambda x: sp.Matrix([real.polar(bin_,x,k) for bin_ in edges])
        basis = jac(u).nullspace()
        v = sum((rng.randint(1,7)*b for b in basis),sp.zeros(k,1))
        x,y = [[a+sign*b for a,b in zip(u,v)] for sign in (1,-1)]
        if 0 in x+y or sorted(map(abs,x))==sorted(map(abs,y)):
            continue
        def full(w):
            if jac(w).rank()!=k:
                return False
            if field=='real':
                return True
            skew = [[sum((int(j==l)*w[i]-int(i==l)*w[j])
                         for i,j in bin_) for l in range(k)] for bin_ in edges]
            return sp.Matrix(skew).rank()==k-1
        if full(x) and full(y):
            return True
    return False


def stabilizer(n,s):
    return len({tuple((a+u*i)%n for i in s) for a in range(n) for u in (1,-1)
                if {(a+u*i)%n for i in s}==set(s)})


def subgroup_obstruction(n,s,field):
    # Reversing the coset means, or phase-shifting a channel on full cosets.
    for q in range(1,n):
        if n%q:
            continue
        h=n//q
        counts=[sum(i%q==j for i in s) for j in range(q)]
        partial=[j for j,v in enumerate(counts) if 0<v<h]
        if not partial and (h>=3 or field=='complex'):
            return 'channel'
        if not partial and h==2 and len(s)>=6:
            residues=[j for j,v in enumerate(counts) if v]
            # Negacyclic real lag coordinates: the middle lag vanishes.
            labs={min((i-j)%q,(j-i)%q) for i in residues for j in residues}
            if sum(2*d!=q for d in labs)<=len(residues):
                return 'odd-parity'
        for a in range(q):
            if all(counts[(a-j)%q]==v for j,v in enumerate(counts)) and all(
                (a-j)%q==j for j in partial) and any(
                v==h and (a-j)%q!=j for j,v in enumerate(counts)):
                if field=='real' or len(partial)<=1:
                    return 'mean-reflection'
        if len(partial)==1 and h in counts:
            sites=[i for i in s if i%q==partial[0]]
            nontrivial=any(2*(i-sites[0])%n for i in sites)
            if nontrivial and any({(a-i)%n for i in sites}==set(sites)
                                  for a in range(n)):
                return 'filter'
    return None


def bound(n,s,t,field,c):
    if field=='real':
        try:
            return real.bound(n,s,t,c)
        except AssertionError:
            return False
    return comp.bound(n,s,t,c)


@cache
def lag_arrays(n,rivals):
    sites=np.array(rivals,dtype=np.int16)
    return (sites[:,:,None]-sites[:,None,:])%n


@cache
def factor_signature(n,s,field,p):
    rng=Random(328833)
    h=[0]+[rng.randrange(p) for _ in range(n-1)]
    if field=='real':
        h=[h[min(i,n-i)] for i in range(n)]
    mat=nmod_mat([[h[(i-j)%n] for j in s] for i in s],p)
    return [tuple(map(int,f.coeffs())) for f,_ in mat.charpoly().factor()[1]]


@cache
def factor_index(n,rivals,field,p):
    index={}
    for t in rivals:
        for key in factor_signature(n,t,field,p):
            index.setdefault(key,[]).append(t)
    return index


def one_normal(n,s,field):
    # Batch exact determinant certificates, without division. Zero pivots
    # are inconclusive and pass to the full tangent/Hilbert calculation.
    p=real.P
    if field=='real':
        hs=real.normals(n,s)[0]
    else:
        rank,hs,_=comp.local(n,s)
        if rank<2*len(s)-1:
            raise ValueError('source rank below the dimension bound')
    rng=Random(722)
    weights=[rng.randrange(p) for _ in hs]
    normal=[sum(a*b for a,b in zip(v,weights))%p for v in zip(*hs)]
    if field=='real':
        normal=[normal[min(d,n-d)]*(2 if 2*d%n==0 else 1) for d in range(n)]
    return normal


affine_sources={}


@cache
def simple_dual(n,s,field,p):
    try:
        h=one_normal(n,s,field)
    except (AssertionError,ValueError):
        return False
    return nmod_mat([[h[(i-j)%n] for j in s] for i in s],p).rank()==len(s)-1


@cache
def possibly_defective(n,rivals,field,p):
    return tuple(t for t in rivals if not simple_dual(n,affine_sources[t],field,p))


def pending(n,s,rivals,field):
    normal=one_normal(n,s,field)
    p=real.P
    if n>=22:
        at_source=nmod_mat([[normal[(i-j)%n] for j in s] for i in s],p)
        if at_source.rank()==len(s)-1:
            index=factor_index(n,rivals,field,p)
            shortlist=set()
            for key in factor_signature(n,s,field,p):
                shortlist.update(index[key])
            rivals=tuple(sorted(shortlist))
            # Small shortlists are mostly unique to a source.
            sites=np.array(rivals,dtype=np.int16)
            labels=(sites[:,:,None]-sites[:,None,:])%n
        else:
            if n>=24 and stabilizer(n,s)>1:
                rivals=possibly_defective(n,rivals,field,p)
            labels=lag_arrays(n,rivals)
    else:
        labels=lag_arrays(n,rivals)
    mats=np.asarray(normal,dtype=np.int64)[labels]
    good=np.ones(len(rivals),dtype=bool)
    for j in range(len(s)):
        good &= mats[:,0,0]!=0
        mats=(mats[:,0:1,0:1]*mats[:,1:,1:]-mats[:,1:,0:1]*mats[:,0:1,1:])%p
    return (rivals[i] for i in np.flatnonzero(~good))


def verdict(n,s,field,rivals,old):
    k=len(s)
    if k<=1:
        return 'small','small'
    anti=n%2==0 and any((i+n//2)%n in s for i in s)
    if k==2:
        v='dimension' if field=='complex' and anti else 'small'
        return v,v
    prior=old.get((n,s))
    if prior:
        val=prior[field=='complex']
        v='prior-yes' if val=='unique' else 'prior-no'
        return v,v
    f=sum(map(bool,real.bins(n,s)))
    if f<k or (field=='complex' and f==k and anti):
        return 'dimension','dimension'
    # Do not infer failure from an unsuccessful rank certificate.
    family=subgroup_obstruction(n,s,field)
    if family:
        return family,family
    if f==k:
        if k>=5 or field=='complex':
            return 'parity','parity'
        if regular(n,s,field):
            return 'charts','charts'
        return '?','?'
    count=stabilizer(n,s)
    if not bound(n,s,s,field,count):
        # Bad modular specializations sometimes have extra solutions.
        fn=real.normals if field=='real' else comp.local
        for shift in (73,819,6551):
            specializations[n,s]=shift
            fn.cache_clear()
            if bound(n,s,s,field,count):
                break
        else:
            if field=='real' and compressed_slice(n,s) is not None:
                return 'slice','slice'
            return '?','?'
    for q in range(1,n):
        if n%q:
            continue
        blocks=[[i for i in s if i%q==j] for j in range(q)]
        partial=[b for b in blocks if 0<len(b)<n//q]
        if len(partial)!=1 or not any(len(b)==n//q for b in blocks):
            continue
        b=partial[0]
        y=(set(s)-set(b)) | {(2*b[0]-i)%n for i in b}
        if min(orbit(n,y,False))!=s:
            return 'rank','cross-filter'
    for t in pending(n,s,rivals,field):
        if s!=t and not (bound(n,s,t,field,0) or bound(n,t,s,field,0)):
            return 'rank','?'
    return 'rank','rank'


def run(n,p,path,resume=False):
    real.P=comp.P=p
    real.normals.cache_clear()
    comp.local.cache_clear()
    old=old_table()
    existing=set()
    if resume and path.exists():
        if path.name!=f'{n}-{p}.csv':
            raise ValueError('Resume requires the filename N-prime.csv.')
        # Discard a last row interrupted part-way through a buffered write.
        with path.open('rb+') as raw:
            data=raw.read()
            raw.truncate(data.rfind(b'\n')+1)
        with path.open() as src:
            existing={(int(r['k']),r['S']) for r in csv.DictReader(src) if r['complex_unknown']}
    with path.open('a' if existing else 'w') as out:
        w=csv.writer(out,lineterminator='\n')
        if not existing:
            w.writerow('N k S D dihedral_classes real_known real_unknown complex_known complex_unknown'.split())
        for k in range(n+1):
            reps=support_lists(n,k)
            groups={}
            affine={}
            remaining=set(reps)
            affine_sources.clear()
            while remaining:
                t=remaining.pop()
                images={min(orbit(n,tuple(u*i%n for i in t),False)) for u in units(n)}
                remaining.difference_update(images)
                rep=min(images)
                affine[rep]=len(images)
                affine_sources.update(dict.fromkeys(images,rep))
            for t in reps:
                labs={min((i-j)%n,(j-i)%n) for i in t for j in t}
                sig=tuple(d in labs for d in range(n//2+1))
                groups.setdefault(sig,[]).append(t)
            groups={sig:tuple(ts) for sig,ts in groups.items()}
            for s,size in sorted(affine.items()):
                if (k,' '.join(map(str,s))) in existing:
                    continue
                sig=tuple(map(bool,real.bins(n,s)))
                vals=[v for fld in ('real','complex') for v in verdict(n,s,fld,groups[sig],old)]
                w.writerow([n,k,' '.join(map(str,s)),sum(sig),size,*vals])
            out.flush()
            for fn in (real.bins,real.normals,comp.labels,comp.local,lag_arrays,
                       factor_signature,factor_index,simple_dual,possibly_defective):
                fn.cache_clear()


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('N',type=int)
    ap.add_argument('output',type=Path)
    ap.add_argument('--prime',type=int,choices=(65537,1000003),default=65537)
    ap.add_argument('--resume',action='store_true',help='continue N-prime.csv from its last complete row')
    args=ap.parse_args()
    run(args.N,args.prime,args.output,args.resume)
