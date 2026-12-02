"""Bihomogeneous rank certificates for the physical complex genericity convention."""
from functools import cache
from itertools import combinations, combinations_with_replacement as multisets, product
from random import Random
from classify import P, images, kernel


@cache
def labels(n,s):
    return tuple(tuple((a-b)%n for b in s) for a in s)


@cache
def local(n,s):
    k = len(s)
    rng = Random(19233+sum(2**a for a in s))
    x,z = [[rng.randrange(1,P) for _ in s] for _ in range(2)]
    jac = [[0]*(2*k) for _ in range(n)]
    data = [0]*n
    for i,row in enumerate(labels(n,s)):
        for j,h in enumerate(row):
            jac[h][i] += z[j]
            jac[h][k+j] += x[i]
            data[h] += x[i]*z[j]
    h = kernel(zip(*jac),n)
    assert data[0]%P
    return n-len(h), h, data


def bound(n,s,t,limit):
    rank,h,data = local(n,s)
    k = len(t)
    if rank!=2*k-1:
        return False
    table = labels(n,t)
    left,right = [],[]
    for normal in h:
        mat = [[normal[lag] for lag in row] for row in table]
        left.extend(zip(*mat))
        right.extend(mat)
    u,v = kernel(left,k),kernel(right,k)
    if not u or not v:
        return True
    if len(u)*len(v)==1 and limit>0:
        return True
    coords = list(product(range(len(u)),range(len(v))))
    forms = [[0]*len(coords) for _ in range(n)]
    for col,(a,b) in enumerate(coords):
        for i,row in enumerate(table):
            for j,lag in enumerate(row):
                forms[lag][col] += u[a][i]*v[b][j]
    qs = [[(c*data[0]-f*data[lag])%P for c,f in zip(row,forms[0])]
          for lag,row in enumerate(forms)]
    for d in range(max(limit,1),max(limit,1)+3):
        mons = [list(multisets(range(len(space)),d)) for space in (u,v)]
        cols = {mon:i for i,mon in enumerate(product(*mons))}
        if len(cols)>400:
            break
        def rows():
            for mu,mv in product(multisets(range(len(u)),d-1),multisets(range(len(v)),d-1)):
                idx = [cols[(tuple(sorted(mu+(a,))),tuple(sorted(mv+(b,))))] for a,b in coords]
                for form in qs:
                    row = [0]*len(cols)
                    for j,c in zip(idx,form):
                        row[j] = c
                    yield row
        if kernel(rows(),len(cols),False)<=limit:
            return True
    return False


if __name__ == '__main__':
    unresolved = []
    for n in range(1,13):
        for k in range(1,n//2+1):
            groups = {}
            for s in sorted({min(images(n,a)) for a in combinations(range(n),k)}):
                lags = frozenset(x for row in labels(n,s) for x in row)
                if sum(h<=n//2 for h in lags)>k:
                    groups.setdefault(lags,[]).append(s)
            for group in groups.values():
                for s in group:
                    if not bound(n,s,s,sum(t==s for t in images(n,s))):
                        unresolved.append((n,s,local(n,s)[0]))
                for s,t in combinations(group,2):
                    if local(n,s)[0]!=local(n,t)[0]:
                        assert {s,t} & {(0,1,3,6,7,9)} and n==12
                        continue
                    assert bound(n,s,t,0) or bound(n,t,s,0),(n,s,t)
    print('Uncertified physical complex diagonals:',unresolved)
    assert len(unresolved)==5 and min(n for n,s,r in unresolved)==10
