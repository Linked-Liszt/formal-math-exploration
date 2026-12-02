"""Exact Fourier determinant identities, including all binary plates at n=4,5,6."""
import itertools
import sympy as sp
from sympy.polys.matrices import DomainMatrix

def four_bin(klein,sep=1):
    a,b,c = sp.symbols('a b c',nonzero=True)
    def kernel(sign):
        w = sp.I**sign
        return [sum(d**sign*((-1)**((j&t).bit_count()) if klein else w**((j*t)%4))
                    for t,d in enumerate([sp.S.One,a,b,c])) for j in range(4)]
    h,g=kernel(1),kernel(-1)
    rows=[]
    for j in range(4):
        k=j^sep if klein else (j-sep)%4
        rows.append([h[j]*g[j],h[j]*g[k],h[k]*g[j],h[k]*g[k]])
    return DomainMatrix.from_Matrix(sp.Matrix(rows)).det()==0

def binary_fail(n):
    # Work in Q[z]/Phi_n. Global sign and cyclic translation preserve rank.
    K=sp.QQ.cyclotomic_field(n)
    w=K.unit
    assert w**n==K.one and all(w**j!=K.one for j in range(1,n))
    for tail in itertools.product((1,-1),repeat=n-1):
        d=(1,)+tail
        h=[sum((K(v)*w**((j*k)%n) for k,v in enumerate(d)),K.zero) for j in range(n)]
        rows=[[h[(j-u)%n]*h[(v-j)%n] for u in (0,1) for v in (0,1)] for j in range(n)]
        if DomainMatrix(rows,(n,4),K).rank()==4:
            return False
    return True

if __name__=='__main__':
    assert four_bin(False) and four_bin(True) and not four_bin(False,2)
    assert all(binary_fail(n) for n in (4,5,6))
