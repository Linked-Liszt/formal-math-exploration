"""Certified (conservative) global lower gain of the 12-bin binary Fresnel plate."""
import itertools
from flint import acb,arb,acb_mat,ctx
import numpy as np
from scipy.linalg import qr

def columns(a):
    numeric=np.array([[complex(a[j,k]) for k in range(a.ncols())] for j in range(a.nrows())])
    return list(map(int,qr(numeric,pivoting=True,mode='economic')[2][:a.nrows()]))

def sub(a,rows,cols):
    return acb_mat([[a[j,k] for k in cols] for j in rows])

def normbound(a):
    return sum(abs(a[j,k])**2 for j in range(a.nrows()) for k in range(a.ncols())).sqrt()

def check():
    ctx.prec=224
    n,s=12,4
    word='002022220020'
    root=acb(arb(1)/n).exp_pi_i()
    def entry(j,k):
        return sum(acb(0,1)**int(c)*root**((2*j*t+(t-k)**2)%(2*n)) for t,c in enumerate(word))/n
    A=[[entry(j,k) for k in range(s)] for j in range(n)]
    L=acb_mat([[a*b.conjugate() for a in row for b in row] for row in A])
    piv=columns(L)
    free=[k for k in range(s*s) if k not in piv]
    R=sub(L,range(n),piv).inv()
    rhs=-R*sub(L,range(n),free)
    K=acb_mat([[rhs[piv.index(j),k] if j in piv else int(j==free[k]) for k in range(4)] for j in range(16)])
    # Coefficients of each of sixteen cubics as commutative monomials (sorted tuple).
    cubics=[]
    for rows in itertools.combinations(range(s),3):
        for cols in itertools.combinations(range(s),3):
            coeff={}
            for perm in itertools.permutations(range(3)):
                sign=(-1)**sum(a>b for a,b in itertools.combinations(perm,2))
                idx=[rows[j]*s+cols[perm[j]] for j in range(3)]
                for a,b,c in itertools.product(range(4),repeat=3):
                    m=tuple(sorted([a,b,c]))
                    coeff[m]=coeff.get(m,0)+sign*K[idx[0],a]*K[idx[1],b]*K[idx[2],c]
            cubics.append(coeff)
    degree=5
    mons=list(itertools.combinations_with_replacement(range(4),degree))
    rows=[]
    for mul in itertools.combinations_with_replacement(range(4),degree-3):
        for poly in cubics:
            row={tuple(sorted(m+mul)):v for m,v in poly.items()}
            rows.append([row.get(m,0) for m in mons])
    M=acb_mat(rows)
    B=sub(M,columns(M.transpose()),range(len(mons)))
    invbound=normbound(B.inv())
    r,k=normbound(R),normbound(K)
    # If r*||data|| ≥ 1/2 use 1/(2r). Otherwise use the Macaulay inverse.
    lower=1/((4*k)**degree*invbound*7*r*arb(len(mons)).sqrt())
    assert 1/(2*r)>arb('5.66e-12') and lower>arb('5.66e-12')
    print('12-bin binary Fresnel rigorous lower bound',lower)
    return lower

if __name__=='__main__':
    check()
