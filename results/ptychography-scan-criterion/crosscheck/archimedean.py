"""Direct characteristic-zero rank check for (8, five consecutive scans).
Input entries are Gaussian integers. A modular pilot only selects square minors.
Arb complex balls certify that each selected determinant over C excludes zero.
"""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
import sympy as sp
from flint import acb, acb_mat, nmod_mat, ctx

G = sp.ZZ_I
w = [1,1-sp.I,2+sp.I,-sp.I,-1-2*sp.I,1+2*sp.I,2-3*sp.I,3+sp.I]
n = len(w)


def gauss(z):
    a,b = sp.expand_complex(z).as_real_imag()
    return G(int(a),int(b))


def red(z):
    return (int(z.x)+15*int(z.y))%113


def basis():
    entries = defaultdict(list)
    weights = []
    for d in range(n):
        A = sp.Matrix([[sp.conjugate(w[(j+d-s)%n])*w[(j-s)%n]
                        for j in range(n)] for s in range(5)])
        for piv in combinations(range(n),5):
            B = A[:,piv]
            det = gauss(B.det(method="domain-ge"))
            if red(det):
                break
        else:
            raise ArithmeticError("no unit pivot")
        for j in sorted(set(range(n))-set(piv)):
            v = len(weights)
            weights.append(d)
            entries[(j+d)%n,j].append((v,det))
            for k,col in enumerate(piv):
                C = B.copy()
                C[:,k] = -A[:,j]
                c = gauss(C.det(method="domain-ge"))
                if c:
                    entries[(col+d)%n,col].append((v,c))
    return entries,weights


def main():
    H,weights = basis()
    blocks = defaultdict(list)
    cols = defaultdict(dict)
    for m in combinations_with_replacement(range(len(weights)),3):
        tab = cols[sum(weights[v] for v in m)%n]
        tab[m] = len(tab)
    for rows,cc in product(combinations(range(n),3),repeat=2):
        g = (sum(rows)-sum(cc))%n
        coeff = [G.zero]*len(cols[g])
        for perm in permutations(cc):
            sgn = (-1)**sum(i>j for i,j in combinations(perm,2))
            for a,b,c in product(*(H[i,j] for i,j in zip(rows,perm))):
                j = cols[g][tuple(sorted((a[0],b[0],c[0])))]
                coeff[j] += sgn*a[1]*b[1]*c[1]
        blocks[g].append(coeff)
    for g,rows in sorted(blocks.items()):
        A = nmod_mat([[red(z) for z in row] for row in rows],113)
        echelon,r = A.transpose().rref()
        assert r==len(cols[g])
        pick = [next(j for j in range(len(rows)) if echelon[i,j]) for i in range(r)]
        for prec in (128,256,512,1024,2048,4096):
            ctx.prec = prec
            B = acb_mat([[acb(int(z.x),int(z.y)) for z in rows[i]] for i in pick])
            v = B.det()
            if v.is_finite() and not v.contains(0):
                break
        else:
            raise ArithmeticError("determinant enclosure inconclusive")
        print("weight",g,"dimension",r,"bits",prec,"det",v.str(6),flush=True)


if __name__=="__main__":
    main()
