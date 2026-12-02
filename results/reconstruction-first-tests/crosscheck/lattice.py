"""Write exact quotient homomorphisms for integer moment lattices to a text file."""
from math import comb
import sys
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import hermite_normal_form
from sympy.polys.matrices.normalforms import smith_normal_decomp
from sympy.polys.matrices import DomainMatrix

n,k=map(int,sys.argv[1:3])
V=Matrix([[comb(i,j) for i in range(n)] for j in range(k)])
for classes in [(1,2),(0,2),(0,1),(2,)]:
    W=V[:,[i for i in range(n) if i%3 in classes]]
    H=hermite_normal_form(W)
    assert H.rows==H.cols
    D,U,T=(a.to_Matrix() for a in smith_normal_decomp(DomainMatrix.from_Matrix(H).convert_to(ZZ)))
    assert D==U*H*T and abs(U.det())==abs(T.det())==1
    R=U*V
    mods=[(i,abs(D[i,i])) for i in range(k) if abs(D[i,i])>1]
    print(len(mods))
    for i,m in mods:
        row=[int(v%m) for v in R.row(i)]
        assert all(row[j]==0 for j in range(n) if j%3 in classes)
        print(m,*row)
