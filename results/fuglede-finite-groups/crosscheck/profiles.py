"""Referee's exact PROFILE instance solver. Values on an interpolation grid
are the primary inputs. Solve the homogeneous moment equations by elimination.
No code or catalogues from the submission are used.
"""
from collections import defaultdict
from functools import cache
from itertools import product
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[1]


def inverse(matrix, p):
    n = len(matrix)
    a = np.column_stack((matrix, np.eye(n, dtype=int))) % p
    for i in range(n):
        k = next(k for k in range(i, n) if a[k, i])
        a[[k, i]] = a[[i, k]]
        a[i] = a[i] * pow(int(a[i, i]), -1, p) % p
        for k in range(n):
            if k != i:
                a[k] = (a[k] - a[k, i] * a[i]) % p
    return a[:, n:]


@cache
def catalogue(p, d, h):
    """Every vector of first d+1 samples has exactly one polynomial."""
    vand = np.array([[pow(t, j, p) for j in range(d+1)] for t in range(p)])
    interpolate = inverse(vand[:d+1], p).T
    rows = []
    for start in range(0, (h+1)**(d+1), 32768):
        num = np.arange(start, min(start+32768, (h+1)**(d+1)))
        sample = np.column_stack([num // (h+1)**i % (h+1) for i in range(d+1)])
        coeff = sample @ interpolate % p
        values = coeff @ vand.T % p
        keep = (values.sum(1) == 2*p) & (values.max(1) <= h) & (values.max(1) > 2)
        for c, v in zip(coeff[keep], values[keep]):
            rows.append((tuple(map(int,c)),tuple(map(int,v))))
    return rows


def models(p, h, mask, canonical=True, first=False):
    assert mask >> p == 1
    slopes = [s for s in range(p) if not (mask >> s & 1)]
    L = len(slopes)
    d = L-2
    rows = catalogue(p, d, h)
    if not rows:
        return 0
    # A translation permits the least cyclic rotation on each of two slopes.
    fixed = [(c,v) for c,v in rows if all(v <= v[t:]+v[:t] for t in range(1,p))]
    offsets = [[(y-s*x)%p for s in slopes] for x,y in product(range(p),repeat=2)]

    @cache
    def equations(j, free, piv):
        moment = np.array([[pow(s,a,p) for s in slopes] for a in range(j+1)])
        return (-inverse(moment[:,piv],p) @ moment[:,free]) % p

    def search(j, domains):
        if j == 0:
            count = 0
            for chosen in product(*domains):
                values = [v for c,v in chosen]
                if (sum(v[0] for v in values)-2*(L-1)) % p:
                    continue
                if all(sum(v[t] for v,t in zip(values,idx))-2*(L-1)
                       in (0,p,2*p) for idx in offsets):
                    count += 1
                    if first:
                        return count
            return count
        groups = []
        for domain in domains:
            g = defaultdict(list)
            for row in domain:
                g[row[0][j]].append(row)
            groups.append(g)
        idx = sorted(range(L), key=lambda i:len(groups[i]))
        free, piv = tuple(idx[:L-j-1]), tuple(idx[L-j-1:])
        solve = equations(j,free,piv)
        count = 0
        for coeffs in product(*(groups[i] for i in free)):
            determined = solve @ coeffs % p
            if all(x in groups[i] for i,x in zip(piv,determined)):
                picked = dict(zip(free,coeffs))
                picked.update(zip(piv,determined))
                count += search(j-1, [g[picked[i]] for i,g in enumerate(groups)])
                if count and first:
                    return count
        return count

    return search(d, [fixed if canonical and i<2 else rows for i in range(L)])


if __name__ == '__main__':
    for p in (11,13):
        for entry in (ROOT/'certificates'/f'manifest-{p}.txt').read_text().splitlines():
            name = entry.split()[0]
            _,kind,h,bits = name.split('-')
            if kind == 'profile':
                assert models(p,int(h),int(bits)) == 0, name
                print(name,'0',flush=True)
    print('five unnormalized',models(5,4,35,canonical=False))
    assert models(13,6,sum(1<<s for s in [0,1,2,3,5,6,9,13]),first=True)
