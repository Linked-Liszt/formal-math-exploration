from itertools import product, combinations
from fractions import Fraction as Q
from exact import mul, conj, norm
# Multiplication coefficient c in cx+b; c may be the conjugate of a stored sensing row.
rows = [((0,0),(1,0)), ((1,0),(0,0)), ((1,0),(1,0)), ((1,0),(0,1)),
        ((0,1),(1,0)), ((2,-1),(2,1))]
def det3(M):
    a,b,c = M
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
for m in range(3,6):
    for frame in product(rows,repeat=m):
        lifted, centers = [],[]
        for c,b in frame:
            p,q = mul(b,conj(c))
            lifted.append((norm(c),2*p,2*q))
            if norm(c):
                centers.append((1,-Q(p,norm(c)),-Q(q,norm(c))))
        assert any(map(det3,combinations(lifted,3))) == any(map(det3,combinations(centers,3)))
assert det3([(1,0,0),(1,2,0),(1,0,2)])==4
for h in (1,5,100):
    for d in range(2,5):
        # Perturb the first measurement with offset i by adding i/h times x_2.
        def data(sign):
            x = [(0,sign),(-h,0)]+[(0,0)]*(d-2)
            out = []
            for base in ((0,1),(0,0),(1,0)):
                for j,(u,v) in enumerate(x):
                    imag = v+base[1]
                    if base==(0,1) and j==0:
                        imag += Q(x[1][0],h)
                    out.append((u+base[0])**2+imag**2)
            return out
        assert data(1)==data(-1)
print("3.3 FAIL d=1; determinant criterion checked m=3..5. Perturbation controls d=2..4.")
