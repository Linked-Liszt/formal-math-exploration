"""Independent Hessian-norm contraction test at the published rational centers."""
import ast
from pathlib import Path
from flint import arb, acb, arb_mat, ctx

ctx.prec=192
source=Path(__file__).resolve().parents[1]/'reference/transverse.py'
tree=ast.parse(source.read_text())
centers=next(ast.literal_eval(node.value) for node in tree.body
             if isinstance(node,ast.Assign) and node.targets[0].id=='CENTERS')


def row_norm(M):
    return max(sum(abs(M[i,j]) for j in range(M.ncols())).upper() for i in range(M.nrows()))


for n in range(8,12):
    word='10203333103'[:n]
    root=acb(arb(2)/n).exp_pi_i()
    ii=acb(0,1)
    c=list(map(arb,centers[n].split()))
    H=[]
    J=[]
    residual=[]
    for j in range(n):
        a=[sum(ii**int(v)*root**((j-k)*t) for t,v in enumerate(word))/n for k in range(4)]
        dx=[v*q for v in a[1:] for q in [1,ii]]+[acb(0)]*5
        dy=[acb(0)]*6+[a[1],a[2],ii*a[2],a[3],ii*a[3]]
        x=a[0]+sum(v*q for v,q in zip(dx,c))
        y=sum(v*q for v,q in zip(dy,c))
        residual.append([abs(x)**2-abs(y)**2])
        J.append([2*(x.conjugate()*v-y.conjugate()*w).real for v,w in zip(dx[:n],dy[:n])])
        H.append(sum(abs(2*(dx[k].conjugate()*dx[l]-dy[k].conjugate()*dy[l]).real)
                     for k in range(n) for l in range(n)))
    # For the exact inverse C of J(c), ||I-CJ(q)|| is bounded by
    # ||C|| times the maximal absolute Hessian row sum times the box radius.
    C=arb_mat(J).inv()
    r=arb('1e-8')
    displacement=row_norm(C*arb_mat(residual))
    lipschitz=row_norm(C)*max(h.upper() for h in H)*r
    assert lipschitz<1 and displacement+r*lipschitz<r
    print(n,'center displacement <',displacement.upper(),'contraction <',lipschitz.upper())
