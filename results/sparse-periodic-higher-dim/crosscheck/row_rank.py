"""Physical lag Jacobian at a common Gaussian-integer input on two masks."""
from itertools import product
import sympy as s

pts=list(product(range(2),range(2),range(3)))
def jac(mask,x):
    def val(i,h,sign):
        coords=tuple((u+sign*v)%n for u,v,n in zip(pts[i],h,(2,2,3)))
        return x.get(pts.index(coords),0)
    rows=[]
    for h in pts:
        row=[]
        for i in mask:
            f=s.conjugate(val(i,h,1))
            g=val(i,h,-1)
            row.extend([f+g,s.I*(f-g)])
        rows.extend([[part(z) for z in row] for part in (s.re,s.im)])
    return s.Matrix(rows).rank()

for source,target in [((0,1,2,3,4,8),(0,1,2,3,7,8)),
                      ((0,1,2,3,4,5,8),(0,1,2,3,6,7,8))]:
    overlap=set(source)&set(target)
    x={j:(j+2)**2+(j**3+1)*s.I for j in overlap}
    def lags(mask):
        return {tuple((a-b)%m for a,b,m in zip(pts[i],pts[j],(2,2,3)))
                for i in mask for j in mask}
    assert lags(source)==lags(target)
    ranks=[jac(mask,x) for mask in (source,target)]
    print(len(source),len(lags(source)),ranks)
    assert ranks==[len(lags(source))]*2
