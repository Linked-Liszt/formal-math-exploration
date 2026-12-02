"""C-L-M-P 4.3. Test all primitive roots in an algebraic closure of F_q by polynomial gcd."""
from itertools import combinations
from functools import cache
from fourier import determinant, cyclotomic, divmod_monic

def normalize(poly,q):
    p = [c%q for c in poly]
    while p and not p[-1]:
        p.pop()
    return [(c*pow(p[-1],-1,q))%q for c in p]

@cache
def nonzero(n,A,B):
    det = determinant(n,A,B)
    for q in (2,3,5,7):
        if n%q==0:
            continue
        a,b = normalize(cyclotomic(n),q),normalize(det,q)
        while b:
            a,b = b,normalize(divmod_monic(a,b)[1],q)
        if len(a)!=1:
            return False
    return True

for n in range(1,9):
    for start in range(n):
        for d in range(n):
            for size in range(1,n+1):
                A = tuple(sorted((start+t*d)%n for t in range(size)))
                if len(set(A)) != size:
                    break
                for B in combinations(range(n),size):
                    if len({d*b%n for b in B}) == size:
                        assert nonzero(n,A,B)
assert not nonzero(4,(0,2),(0,2))
print("4.3 PASS all AP row masks, M=1..8, q in {2,3,5,7} coprime to M.")
