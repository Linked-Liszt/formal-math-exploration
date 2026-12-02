"""Rebuild the ten existential trees and compare all clauses up to sibling/ID order."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from hashlib import sha256
from math import prod
import numpy as np
from geometry import explicit_grid, field, grid, scratch

def canonical(points):
    return min(tuple(sorted(((x-u)%13,(y-v)%13) for x,y in points)) for u,v in points)

def orbit_keys():
    q=explicit_grid()
    good=set(range(7))|{13}
    keys=set()
    # Enumerate images of basis vectors, then translate a site to the origin.
    for a,b,c,d in product(field,repeat=4):
        if (a*d-b*c)%13==0: continue
        def image(s):
            u,v=(b,d) if s==13 else (a+b*s,c+d*s)
            return 13 if u%13==0 else v*pow(u,-1,13)%13
        if all(image(s) in good for s in good):
            keys.add(canonical([((a*x+b*y)%13,(c*x+d*y)%13) for x,y in q]))
    return keys

def mask_orbit(mask):
    generators=[[(i+1)%13 for i in field]+[13], [2*i%13 for i in field]+[13],
                [13]+[pow(i,-1,13) for i in range(1,13)]+[0]]
    seen={mask}
    todo=[mask]
    while todo:
        m=todo.pop()
        for g in generators:
            n=frozenset(g[s] for s in m)
            if n not in seen:
                seen.add(n)
                todo.append(n)
    return seen

@cache
def catalogue(d,h):
    """Loop over all monomial coefficient vectors; no sample-domain interpolation."""
    basis=np.array([[pow(t,j,13) for t in field] for j in range(d+1)])
    powers=np.array([13**j for j in range(d+1)])
    rows=[]
    for start in range(0,13**(d+1),20000):
        co=(np.arange(start,min(start+20000,13**(d+1)))[:,None]//powers)%13
        y=co@basis%13
        ok=(y.sum(axis=1)==39)&(y.max(axis=1)<=h)&(y.max(axis=1)>3)
        for c,v in zip(co[ok],y[ok]):
            rows.append((tuple(map(int,c)),tuple(map(int,v))))
    return rows

def fingerprint(children):
    return sha256(b''.join(sorted(children))).digest()

dead=fingerprint([])

def read_tree(path):
    nodes={}
    referenced=set()
    with path.open() as stream:
        header=next(stream).split()
        for line in stream:
            v,*tail=map(int,line.split())
            assert tail.pop()==0
            if v>0:
                assert not tail
                root=v
                continue
            assert -v not in nodes and all(w in nodes and w not in referenced for w in tail)
            referenced.update(tail)
            nodes[-v]=fingerprint([nodes[w] for w in tail])
    assert len(nodes)==int(header[2]) and referenced==nodes.keys()-{root}
    return nodes[root]

def tree(mask,H,keys):
    bad=sorted(set(field)-mask)
    L=len(bad)
    d=L-2
    rows=catalogue(d,H)
    anchored=[r for r in rows if r[1]==min(r[1][j:]+r[1][:j] for j in field)]
    denom=[prod(s-u for u in bad if u!=s)%13 for s in bad]
    counts=Counter()
    @cache
    def evaluate(free):
        # c_i * denom_i are evaluations of a polynomial of degree < len(free).
        return [[denom[k]*pow(denom[i],-1,13)*prod((s-bad[j])*pow(bad[k]-bad[j],-1,13)
                for j in free if j!=k)%13 for k in free] for i,s in enumerate(bad)]
    def visit(j,possible):
        counts['internal']+=1
        children=[]
        if j==0:
            for tup in product(*possible):
                counts['leaves']+=1
                masses=[sum(row[1][(y-s*x)%13] for s,row in zip(bad,tup))-3*(L-1) for x,y in grid]
                if set(masses)<={0,13,26,39}:
                    counts['valid']+=1
                    assert max(masses)==13 and canonical([v for v,n in zip(grid,masses) if n]) in keys
                    assert mask==frozenset(list(range(7))+[13])
                children.append(dead)
        else:
            groups=[]
            for domain in possible:
                part=defaultdict(list)
                for row in domain: part[row[0][j]].append(row)
                groups.append(part)
            # The prefix tree is independent of which coordinates parametrize its children.
            free=tuple(sorted(range(L),key=lambda i:(len(groups[i]),-i))[:L-1-j])
            mat=evaluate(free)
            for v in product(*(groups[i] for i in free)):
                coeff=[sum(a*b for a,b in zip(row,v))%13 for row in mat]
                if all(c in g for c,g in zip(coeff,groups)):
                    children.append(visit(j-1,[g[c] for c,g in zip(coeff,groups)]))
        return fingerprint(children)
    root=visit(d,[anchored]*2+[rows]*(L-2))
    bits=sum(1<<s for s in mask)
    assert root==read_tree(scratch/f'profiles-{H}-{bits}.cnf')
    print(H,bits,len(rows),dict(counts),flush=True)
    return counts

if __name__=='__main__':
    keys=orbit_keys()
    assert len(keys)==12
    for k,H in ((7,7),(8,9)):
        remain=set(map(frozenset,combinations(range(14),k)))
        paths=list(scratch.glob(f'profiles-{H}-*.cnf'))
        assert len(paths)==5
        total=Counter()
        for path in sorted(paths):
            bits=int(path.stem.split('-')[-1])
            mask=frozenset(j for j in range(14) if bits>>j&1)
            orbit=mask_orbit(mask)
            assert 13 in mask and orbit<=remain
            remain-=orbit
            total.update(tree(mask,H,keys))
        assert not remain
        print(k,total)
