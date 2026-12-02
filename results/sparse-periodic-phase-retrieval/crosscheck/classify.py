"""Independent rank certificates for real eligible supports. Standard library."""
from itertools import combinations, combinations_with_replacement as multisets
from functools import cache
from random import Random

P = 65537


def kernel(rows, width, basis=True):
    pivots = {}
    for row in rows:
        v = [t % P for t in row]
        for i in range(width):
            if not v[i]:
                continue
            if i not in pivots:
                scale = pow(v[i], -1, P)
                pivots[i] = [a*scale % P for a in v]
                break
            weight = v[i]
            v = [(a-weight*b) % P for a,b in zip(v,pivots[i])]
    if not basis:
        return width-len(pivots)
    result = []
    for free in range(width):
        if free in pivots:
            continue
        x = [0]*width
        x[free] = 1
        for i in sorted(pivots,reverse=True):
            x[i] = -sum(a*b for a,b in zip(pivots[i],x)) % P
        result.append(x)
    return result


def images(n,s):
    for flip in (-1,1):
        for shift in range(n):
            yield tuple(sorted((shift+flip*i) % n for i in s))


@cache
def bins(n,s):
    return tuple(tuple((i,j) for i,a in enumerate(s) for j,b in enumerate(s)
                       if (b-a) % n == h) for h in range(n//2+1))


def polar(edges,x,k):
    out = [0]*k
    for i,j in edges:
        out[i] += x[j]
        out[j] += x[i]
    return out


@cache
def normals(n,s):
    random = Random(892 + sum(2**a for a in s))
    x = [random.randrange(1,P) for _ in s]
    blocks = bins(n,s)
    jac = [polar(edges,x,len(s)) for edges in blocks]
    h = kernel(zip(*jac),len(jac))
    assert len(h) == len(jac)-len(s)
    values = [sum(x[i]*x[j] for i,j in edges) % P for edges in blocks]
    assert values[0]
    return h,values


def bound(n,s,t,c):
    normals_s,data = normals(n,s)
    k = len(t)
    blocks = bins(n,t)
    constraints = []
    for h in normals_s:
        mat = [[0]*k for _ in t]
        for weight,edges in zip(h,blocks):
            for i,j in edges:
                mat[i][j] += weight
                mat[j][i] += weight
        constraints.extend(mat)
    space = kernel(constraints,k)
    m = len(space)
    if m == 0 or (m == 1 and c >= 1):
        return m <= c
    def restricted(edges,a,b):
        return sum(space[a][i]*space[b][j] + (space[b][i]*space[a][j] if a!=b else 0)
                   for i,j in edges)
    pairs = list(multisets(range(m),2))
    forms = [[restricted(edges,a,b) for a,b in pairs] for edges in blocks]
    ratios = [[(data[0]*v-w*u) % P for v,u in zip(form,forms[0])]
              for form,w in zip(forms,data)]
    if m == 1:
        return c >= 1 or any(row[0] for row in ratios)
    for degree in range(max(2,c), max(2,c)+3):
        monomials = {mon:i for i,mon in enumerate(multisets(range(m),degree))}
        if len(monomials)>500:
            break
        def rows():
            for multiplier in multisets(range(m),degree-2):
                idx = [monomials[tuple(sorted(multiplier+pair))] for pair in pairs]
                for q in ratios:
                    row = [0]*len(monomials)
                    for j,v in zip(idx,q):
                        row[j] = v
                    yield row
        if kernel(rows(),len(monomials),False) <= c:
            return True
    return False


def census():
    total = eligible = cross = 0
    exceptions = []
    for n in range(1,13):
        for k in range(1,n//2+1):
            reps = {min(images(n,s)) for s in combinations(range(n),k)}
            if n>=4:
                total += len(reps)
            groups = {}
            for s in sorted(reps):
                signature = tuple(bool(edges) for edges in bins(n,s))
                if sum(signature)>k:
                    groups.setdefault(signature,[]).append(s)
            for group in groups.values():
                eligible += len(group)
                for s in group:
                    c = sum(t==s for t in images(n,s))
                    if not bound(n,s,s,c):
                        exceptions.append((n,s))
                for s,t in combinations(group,2):
                    assert bound(n,s,t,0) or bound(n,t,s,0), (n,s,t)
                    cross += 1
    print(total, 'classes (N=4..12),',eligible,'eligible,',cross,'cross-support exclusions')
    for case in exceptions:
        print('Uncertified diagonal:', case)
    return exceptions


if __name__ == '__main__':
    exceptional = census()
    assert len(exceptional) == 6 and min(n for n,s in exceptional)==10
