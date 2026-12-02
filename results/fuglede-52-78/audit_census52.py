"""Reconstruct the height-ten quotient census from sampled intercepts and Gaussian elimination."""
from functools import cache
from itertools import product
from pathlib import Path
import json
import numpy as np

P = 13
HERE = Path(__file__).resolve().parent

@cache
def inverse(v):
    a = np.array(v, dtype=np.int64)
    n = len(a)
    work = np.column_stack((a, np.eye(n, dtype=np.int64)))
    for i in range(n):
        k = next(k for k in range(i,n) if work[k,i] % P)
        work[[i,k]] = work[[k,i]]
        work[i] = work[i] * pow(int(work[i,i]) % P,-1,P) % P
        for k in range(n):
            if k != i:
                work[k] = (work[k]-work[k,i]*work[i]) % P
    return work[:,n:]

@cache
def catalogue(d):
    v = np.array([[pow(t,j,P) for j in range(d+1)] for t in range(P)])
    interp = inverse(tuple(map(tuple,v[:d+1].tolist())))
    out = []
    for start in range(0,11**(d+1),8192):
        a = np.arange(start,min(start+8192,11**(d+1)))
        samples = np.column_stack([a//11**j % 11 for j in range(d+1)])
        coefficients = samples @ interp.T % P
        counts = coefficients @ v.T % P
        ok = (counts.max(axis=1)<=10) & (counts.max(axis=1)>4) & (counts.sum(axis=1)==52)
        out.extend((tuple(map(int,c)),tuple(map(int,g))) for c,g in zip(coefficients[ok],counts[ok]))
    return out

def canonical_translation(g):
    # Compare in the translation quotient, independently of the profile anchors.
    return min(b''.join(g[((x+dx)%P)*P:((x+dx)%P+1)*P][dy:]+
                        g[((x+dx)%P)*P:((x+dx)%P+1)*P][:dy] for x in range(P))
               for dx,dy in product(range(P),repeat=2))

def enumerate_grids(mask):
    s = [i for i in range(P) if i not in mask]
    count = len(s)
    addresses = [tuple((y-k*x)%P for k in s) for x,y in product(range(P),repeat=2)]
    rows = catalogue(count-2)
    least = [row for row in rows if all(row[1]<=row[1][t:]+row[1][:t] for t in range(1,P))]
    found = set()
    @cache
    def permissible(j,domains):
        order = sorted(range(count),key=lambda k:len(domains[k]))
        free, pivots = order[:count-j-1], order[count-j-1:]
        a = tuple(tuple(pow(s[k],t,P) for k in pivots) for t in range(j+1))
        b = np.array([[pow(s[k],t,P) for k in free] for t in range(j+1)])
        coeff = (-inverse(a)@b%P).tolist()
        out = []
        for v in product(*(domains[k] for k in free)):
            w = [sum(x*y for x,y in zip(row,v))%P for row in coeff]
            if all(x in domains[k] for k,x in zip(pivots,w)):
                selected = dict(zip(free,v))
                selected.update(zip(pivots,w))
                out.append(tuple(selected[k] for k in range(count)))
        return out
    def descend(j,pools):
        if j:
            groups = []
            for pool in pools:
                by = {}
                for row in pool:
                    by.setdefault(row[0][j],[]).append(row)
                groups.append(by)
            for values in permissible(j,tuple(tuple(sorted(by)) for by in groups)):
                descend(j-1,[by[x] for by,x in zip(groups,values)])
            return
        for choice in product(*pools):
            target = 4*(count-1)
            if (sum(c[0] for c,g in choice)-target)%P:
                continue
            profiles = [g for c,g in choice]
            grid = bytearray()
            for t in addresses:
                n = sum(g[i] for g,i in zip(profiles,t))-target
                if n not in (0,13,26,39,52):
                    break
                grid.append(n//P)
            else:
                key = canonical_translation(bytes(grid))
                assert key not in found
                found.add(key)
    descend(count-2,[least,least]+[rows]*(count-2))
    return found

def expand(mask,records):
    points = list(product(range(P),repeat=2))
    maps = []
    for a,b,c,d in product(range(P),repeat=4):
        if (a*d-b*c)%P==0:continue
        images = []
        for s in mask:
            x,y = (b,d) if s==P else (a+s*b,c+s*d)
            images.append(y*pow(x,-1,P)%P if x%P else P)
        if set(images)==set(mask):
            maps.append([P*((a*x+b*y)%P)+(c*x+d*y)%P for x,y in points])
    expected = set()
    for r in records:
        g = bytes.fromhex(r['grid'])
        orbit = {canonical_translation(bytes(g[k] for k in indices)) for indices in maps}
        assert len(orbit)==r['translation_classes'] and expected.isdisjoint(orbit)
        expected.update(orbit)
    return expected

if __name__=='__main__':
    total=0
    for path in sorted((HERE/'census').glob('*.json')):
        data=json.loads(path.read_text())
        found=enumerate_grids(data['mask'])
        assert found==expand(data['mask'],data['affine_classes'])
        total+=len(found)
        print(path.stem,len(found),flush=True)
    assert total==2800
