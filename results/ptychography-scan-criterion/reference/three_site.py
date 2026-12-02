"""Three transmitted sites at offsets 0,1,2. Exact nowhere-zero parity-scan theorem."""
import sympy as sp
from scan import Verdict, inputs, algebraic_zero


def geometry(n,probe,scans):
    if n < 6 or n%4 != 2 or len(probe)!=3:
        raise ValueError("requires three probe coefficients and n = 2 mod 4, n >= 6")
    w,t = inputs(n,tuple(probe)+(0,)*(n-3),scans)
    if not all(w[:3]) or sp.Abs(w[0]) == sp.Abs(w[2]):
        raise ValueError("requires nonzero coefficients and unequal endpoint moduli")
    for p in (0,1):
        if set(range(p,n,2))<=set(t):
            return w[:3],set(t),p
    raise ValueError("requires all starts of one parity")


def nowhere_zero(n,probe,scans):
    w,t,p = geometry(n,probe,scans)
    missing = sorted(set(range(1-p,n,2))-t)
    if len(missing)<=1:
        return Verdict("yes","odd endpoint cycle, invertible middle equation, connected other parity")
    # The component starts one odd-vertex step after a missing edge and ends
    # at the start of the next missing edge. Order along the unwrapped arc.
    vertices = list(range(missing[0]+2,missing[1]+1,2))
    base = [sp.S.One]*n
    for s in range(vertices[0]-1,vertices[-1]):
        a = base[s%n]*sp.conjugate(w[0])
        b = base[(s+1)%n]*sp.conjugate(w[1])
        base[(s+2)%n] = sp.cancel(b*sp.conjugate(a)/(sp.conjugate(b)*sp.conjugate(w[2])))
    x,y = base.copy(),base.copy()
    for j in vertices:
        x[j],y[j] = sp.I*base[j],-sp.I*base[j]
    return Verdict("no","relative phase flip on an unanchored path",(tuple(x),tuple(y)))


def recover(n,probe,scans,lag1,lag2):
    """Use inverse DFT coefficients normalized by 1/n, indexed by measured shift.
    Input is assumed to come from a nowhere-zero object in the affirmative regime.
    """
    w,t,p = geometry(n,probe,scans)
    if n-len(t)>1:
        raise ValueError("geometry permits a nowhere-zero collision")
    lag1,lag2 = ({s:sp.sympify(row[s]) for s in t} for row in (lag1,lag2))
    if any(z.has(sp.Float) or z.is_algebraic is not True for row in (lag1,lag2) for z in row.values()):
        raise ValueError("exact algebraic lag data required")
    edges = {s:sp.cancel(lag2[s]/(sp.conjugate(w[2])*w[0])) for s in t}
    if any(algebraic_zero(z) for z in edges.values()):
        raise ValueError("nonzero products required")
    m = n//2
    order = [(p+2*i)%n for i in range(m)]
    start_sq = sp.prod(sp.Abs(edges[s])**((-1)**i) for i,s in enumerate(order))
    x = {p:sp.sqrt(start_sq)}
    for s in order[:-1]:
        x[(s+2)%n] = sp.simplify(edges[s]/sp.conjugate(x[s]))
    for s in order:
        a = sp.conjugate(w[1])*w[0]*sp.conjugate(x[s])
        b = sp.conjugate(w[2])*w[1]*x[(s+2)%n]
        det = sp.simplify(a*sp.conjugate(a)-b*sp.conjugate(b))
        if not algebraic_zero(det):
            x[(s+1)%n] = sp.simplify((sp.conjugate(a)*lag1[s]-b*sp.conjugate(lag1[s]))/det)
            break
    todo = [(s+1)%n]  # anchor from the invertible even/odd middle equation
    while todo:
        j = todo.pop()
        k = (j+2)%n
        if j in t and k not in x:
            x[k] = sp.simplify(edges[j]/sp.conjugate(x[j]))
            todo.append(k)
        k = (j-2)%n
        if k in t and k not in x:
            x[k] = sp.simplify(sp.conjugate(edges[k]/x[j]))
            todo.append(k)
    return tuple(x[j] for j in range(n))
