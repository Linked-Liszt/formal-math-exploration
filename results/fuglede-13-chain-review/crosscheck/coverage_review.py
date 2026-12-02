"""Physical case coverage; projective orbits via GL2, and independent 39/52 row counts."""
from collections import Counter,defaultdict
from itertools import product,combinations
import json
from math import comb
from functools import cache
from pathlib import Path
import re
root=Path(__file__).resolve().parents[2]
F=range(13)
all_dirs=range(14)
def bits(xs):return sum(1<<s for s in xs)
def perms():
    actions=set()
    for a,b,c,d in product(F,repeat=4):
        if (a*d-b*c)%13==0:continue
        def act(x,y):
            X=(a*x+b*y)%13
            return ((c*x+d*y)*pow(X,-1,13))%13 if X else 13
        actions.add(tuple(act(1,s) for s in F)+(act(0,1),))
    assert len(actions)==2184
    return actions
actions=perms()
@cache
def orbit(mask):
    return {bits(perm[i] for i in all_dirs if mask>>i&1) for perm in actions}
def partition(reps,k):
    complete=set()
    for r in reps:
        o=orbit(r)
        assert r.bit_count()==k and not o&complete
        complete|=o
    assert len(complete)==comb(14,k)

def tasks26():
    D=root/'fuglede-finite-groups/certificates'
    cases=defaultdict(list)
    for line in (D/'manifest-13.txt').read_text().splitlines():
        name=line.split()[0]
        p,kind,n,mask=name.split('-')
        n,mask=int(n),int(mask)
        if kind=='chord':
            assert mask==0 and n==8
        else:
            if kind=='profile':assert mask>>13
            for r in orbit(mask):cases[r].append((kind,n))
    for H,n,k0 in [(12,7,7),(6,6,5),(5,5,5),(4,0,5)]:
        req=0
        for k in range(k0,12):
            for slopes in combinations(all_dirs,k):
                checks=cases[bits(slopes)]
                assert any((t=='profile' and v>=H) or (t=='cap' and v<=n) for t,v in checks)
                req+=1
        print('26 literal masks',H,n,req)
def read39():
    D=root/'fuglede-three-dim/certificates'
    for H,k in ((7,7),(9,8)):
        partition([int(p.stem.split('-')[-1]) for p in D.glob(f'profiles-{H}-*.json')],k)
    def compute_grid():
        co=[(7,0,0,0,11),(5,0,12,0,10),(3,0,5,0,6),(3,0,4,0,7),(7,0,7,0,3),(3,0,11,0,2)]
        return [(x,(y-10*x)%13) for x,y in product(F,repeat=2) if
               sum(sum(a*pow((2*y+10-s*(2*x+10))%13,i,13) for i,a in enumerate(c))%13 for s,c in enumerate(co,7))==28]
    Q=compute_grid()
    assert len(Q)==39
    R={r for r in F if len(set(Counter((u+r*t)%13 for u,t in Q).values()))==1 and len({(u+r*t)%13 for u,t in Q})==13}
    rows=[sorted(x for x,t in Q if t==i) for i in (11,1,10)]
    opts=[lists(tuple(xs),tuple(sorted(R)),3) for xs in rows]
    assert list(map(len,opts))==[3,3,68]
    pencils=[(1,i,j) for i,j in product(F,repeat=2)]+[(0,1,i) for i in F]+[(0,0,1)]
    def valid(X):
        D=set()
        for a,b in combinations(X,2):
            v=[(i-j)%13 for i,j in zip(a,b)]
            c=pow(next(i for i in v if i),-1,13)
            D.add(tuple(i*c%13 for i in v))
        return all(sum((a*x+b*y+c*z)%13==0 for x,y,z in D)<=8 for a,b,c in pencils)
    count=0
    for h0,h1 in product(*opts[:2]):
        X=[(x,h,11) for x,h in zip(rows[0],h0)]+[(x,h,1) for x,h in zip(rows[1],h1)]
        if not valid(X):continue
        count+=1
        for hh,offset in product(opts[2],F):
            assert not valid(X+[(x,(h+offset)%13,10) for x,h in zip(rows[2],hh)])
    print('39 terminal',count,count*len(opts[2])*13)
def lists(xs,R,bound):
    def rec(h):
        i=len(h)
        if i==len(xs):
            yield h
            return
        for y in F:
            slopes=Counter((y-v)*pow((xs[i]-xs[j])%13,-1,13)%13 for j,v in enumerate(h))
            if slopes.keys()<=set(R) and max(slopes.values())<bound:
                yield from rec(h+(y,))
    return list(rec((0,)))
@cache
def rowcount(xs,r):
    return len(lists(xs,r,4))
def count(row,r):
    row=sorted(row)
    return rowcount(tuple((x-row[0])%13 for x in row),r)
def cases52():
    D=root/'fuglede-52-78'
    cases={}
    counts=Counter()
    for file in (D/'census').glob('*.json'):
        doc=json.loads(file.read_text())
        for j,record in enumerate(doc['affine_classes']):
            g=bytes.fromhex(record['grid'])
            if max(g)==1:
                cases[file.stem,j]=[divmod(i,13) for i,v in enumerate(g) if v]
            counts[max(g),record['height']]+=1
    for k in (8,9):
        partition([int(f.stem.split('-')[-1]) for f in (D/'census').glob('*.json') if int(f.stem.split('-')[-1]).bit_count()==k],k)
    masks={min(tuple(sorted((a*x+b)%13 for x in s)) for a,b in product(F[1:],F)) for s in combinations(F,9)}
    axes=json.loads((D/'axes52.json').read_text())
    assert len(axes)==len(cases)==47 and {(m,j) for m,j,s in axes}==set(cases)
    total=empty=0
    for m,j,s in axes:
        rows=[[] for t in F]
        for x,y in cases[m,j]:
            rows[x if s==13 else (y-s*x)%13].append(y if s==13 else x)
        manifest=json.loads((D/'certificates'/f'lift-{m}-{j}.json').read_text())
        for r,entry in zip(sorted(masks),manifest,strict=True):
            sizes=[count(row,r) for row in rows if row]
            heavy=sorted(count(row,r) for row in rows if len(row)>=5)
            pairs=0 if 0 in sizes else heavy[0]*heavy[1]
            assert pairs==sum(entry['stats'][:2])
            total+=pairs
            empty+=pairs==0
    print('52 classes, roots, empty:',counts,total,empty)
    partition([8223,8239,8335,8463,8775],6)
def main():
    tasks26()
    read39()
    cases52()
if __name__=='__main__':main()
