"""Motorin--Yamashita 4.1: compute every determinant block of the GL2 normal operator."""
from itertools import product
for q in (2,3,4,5,7):
    def multiply(a,b):
        if q!=4:
            return a*b%q
        # binary polynomials modulo x^2+x+1
        v = (a if b&1 else 0) ^ ((a<<1) if b&2 else 0)
        return v^7 if v&4 else v
    def det(a,b):
        x,y = multiply(a[0],b[1]),multiply(a[1],b[0])
        return x^y if q==4 else (x-y)%q
    points = [a for a in product(range(q),repeat=2) if any(a)]
    for d in range(1,q):
        rows = [{j for j,b in enumerate(points) if det(a,b)==d} for a in points]
        normal = [[len(r&s) for s in rows] for r in rows]
        for k in range(len(points)):
            col = [int(i==k) for i in range(len(points))]
            for eigenvalue in (1,q,q*q):
                col = [sum(c*v for c,v in zip(row,col))-eigenvalue*v for row,v in zip(normal,col)]
            assert not any(col)
print("4.1 PASS all determinant blocks at q=2,3,4,5,7 including the nonprime field.")
