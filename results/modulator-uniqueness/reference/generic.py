"""A split-zero fiber of the projective Segre measurement (PROOF.md).
Grid sizes, support indices and Gaussian phase triples are integral.
"""
from .scalars import integer
from itertools import combinations
import math
from .certificates import factors, roots, random

def _det(rows,p):
    a = [list(row) for row in rows]
    value = 1
    for j in range(len(a)):
        k = next((i for i in range(j,len(a)) if a[i][j]%p), None)
        if k is None:
            return 0
        if j!=k:
            a[j],a[k]=a[k],a[j]
            value=-value
        value=value*a[j][j]%p
        inv=pow(a[j][j],-1,p)
        for row in a[j+1:]:
            ratio=row[j]*inv%p
            for k in range(j+1,len(a)):
                row[k]=(row[k]-ratio*a[j][k])%p
    return value

def split_fiber(n,s,phases,shape=None,support=None):
    n = integer(n, "n")
    s = integer(s, "s")
    p,A,B = factors(n,s,phases,shape,support,large=True)
    if n<2*s:
        return False
    zero = range(2*s-2)
    # Independence of every s rows on the zero coordinates bounds both zero sets.
    for mat in (A,B):
        if any(not _det([mat[i] for i in J],p) for J in combinations(zero,s)):
            return False
    target=None
    for subset in combinations(zero,s-1):
        other = sorted(set(zero)-set(subset))
        minor = lambda mat,idx,k: _det([mat[i] for i in idx]+[mat[k]],p)
        vals=[minor(A,subset,k)*minor(B,other,k)%p for k in (2*s-2,2*s-1)]
        if 0 in vals:
            return False
        ratio=vals[0]*pow(vals[1],-1,p)%p
        if target is None:
            target=ratio
        elif ratio==target:
            return False
    return True

def word(s):
    s = integer(s, "s")
    rng=random.Random(112+s)
    return ''.join(str(rng.randrange(4)) for _ in range(2*s))

if __name__=='__main__':
    for s in range(3,10):
        print(s,word(s),split_fiber(2*s,s,roots(word(s))),flush=True)
