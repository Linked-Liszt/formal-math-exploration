"""Slow exact algebraic fallback. SymPy 1.14. Use a capped process.
Sign-invariant cylindrical decomposition with all coefficient/truncation
projections. Intended for tiny fibres after the fast constructions fail.
The sampler accepts rational polynomials in the declared real variables. Signal sites are canonical residues with rational or Gaussian-rational weights.
"""
from itertools import combinations, product
import sympy as sp
if __package__:
    from .scalars import scalar
else:
    from scalars import scalar

if __package__:
    from .recovery import Group, analyze, _signal
else:
    from recovery import Group, analyze, _signal


def _sign(x):
    # CAD sections are isolated real roots. Reduce a rational polynomial
    # modulo their defining polynomials before attempting a compositum.
    x=sp.expand(x)
    roots=sorted(x.atoms(sp.CRootOf),key=sp.default_sort_key)
    if roots:
        ts=sp.symbols(f"u:{len(roots)}")
        expr=x.xreplace(dict(zip(roots,ts)))
        if expr.is_polynomial(*ts):
            for t,r in zip(ts,roots):
                modulus=r.poly.as_expr().subs(r.poly.gen,t)
                expr=sp.rem(expr,modulus,t)
            if expr==0:
                return 0
            poly=sp.Poly(expr,*ts)
            if poly.domain.is_QQ or poly.domain.is_ZZ:
                # Rational interval arithmetic gives a strict sign, even for
                # dependent roots. Overlap falls back to the exact field test.
                bounds=[]
                for root in roots:
                    root.eval_rational(n=20)
                    interval=root._get_interval()
                    bounds.append(tuple(map(sp.Rational,interval.as_tuple())))
                lo=hi=0
                for powers,c in poly.terms():
                    l=h=c
                    for (a,b),power in zip(bounds,powers):
                        for _ in range(power):
                            products=(l*a,l*b,h*a,h*b)
                            l,h=min(products),max(products)
                    lo,hi=lo+l,hi+h
                if lo>0 or hi<0:
                    return 1 if lo>0 else -1
            x=expr.xreplace(dict(zip(ts,roots)))
    x=scalar(x,"CAD coordinate")
    if x.is_real is not True:
        raise ValueError("CAD coordinate must be real")
    return int(sp.sign(x))


def _projection(polys,t):
    out=set()
    def add(expr):
        for base,_ in sp.factor_list(expr)[1]:
            if base.free_symbols:
                out.add(base)
    forms=[]
    def resultants(a,b):
        for sub in a.subresultants(b):
            for coeff in sub.all_coeffs():
                add(coeff)
    for f in polys:
        a=sp.Poly(f,t)
        cs=a.all_coeffs()
        for c in cs:
            add(c)
        trunc=[]
        for i,c in enumerate(cs[:-1]):
            if c!=0:
                b=sp.Poly.from_list(cs[i:],t)
                resultants(b,b.diff())
                trunc.append(b)
        for other in forms:
            for b,d in product(trunc,other):
                resultants(b,d)
        forms.append(trunc)
    return out


def sample(eqs, neq, variables):
    variables = tuple(variables)
    def polynomial(expr):
        if not variables:
            return scalar(expr, "constraint")
        poly = sp.Poly(expr, *variables)
        coeffs = {powers: scalar(v, "constraint coefficient") for powers,v in poly.terms()}
        if any(not v.is_Rational for v in coeffs.values()):
            raise ValueError("constraint coefficients must be rational")
        return sp.Poly.from_dict(coeffs, variables, domain=sp.QQ).as_expr()
    return _sample(list(map(polynomial, eqs)), list(map(polynomial, neq)), variables)


def _sample(eqs,neq,variables):
    # Eliminate any variable occurring linearly with constant leading coefficient.
    for t in variables:
        for f in eqs:
            a=sp.Poly(f,t)
            if a.degree()==1 and a.LC().is_Rational:
                v=-a.TC()/a.LC()
                rem=tuple(j for j in variables if j!=t)
                reduced=_sample([q.subs(t,v).expand() for q in eqs if q!=f],
                               [q.subs(t,v).expand() for q in neq],rem)
                if reduced is not None:
                    reduced[t]=v.subs(reduced)
                return reduced
    constraints=[(q,True) for q in eqs]+[(q,False) for q in neq]
    if any(not q.free_symbols and (_sign(q)==0)!=eq for q,eq in constraints):
        return None
    levels=[set() for _ in variables]
    def place(q):
        if q.free_symbols:
            j=max(variables.index(v) for v in q.free_symbols)
            levels[j].add(q)
    for q,_ in constraints:
        for base,_ in sp.factor_list(q)[1]:
            place(base)
    for j in reversed(range(1,len(variables))):
        for q in _projection(levels[j],variables[j]):
            place(q)

    def lift(z):
        if any(q.free_symbols<=z.keys() and (_sign(q.subs(z))==0)!=eq for q,eq in constraints):
            return None
        if len(z)==len(variables):
            return z
        j=len(z)
        t=variables[j]
        roots=[]
        for f in levels[j]:
            # Over-cover by conjugates using rational resultants. An auxiliary
            # variable avoids losing everything if another conjugate vanishes
            # identically. Spurious sections only subdivide a true cell.
            if not (f.free_symbols & z.keys()):
                poly=sp.Poly(f,t)
            else:
                aux=sp.Dummy('value')
                expr=aux-f
                for u,a in z.items():
                    if u not in expr.free_symbols:
                        continue
                    if a.is_Rational:
                        expr=expr.subs(u,a)
                    else:
                        expr=sp.resultant(sp.minpoly(a,u),expr,u)
                terms=sp.Poly(expr,aux).terms()
                poly=sp.Poly(terms[-1][1],t)
            if poly.degree()>0:
                roots.extend(poly.sqf_part().real_roots(multiple=True,radicals=False))
        ordered=[]
        for a in sorted(roots):
            if not ordered or _sign(a-ordered[-1]):
                ordered.append(a)
        # Choose rationals in the sectors, algebraic roots on the sections.
        sectors=[sp.S.Zero]
        if ordered:
            sectors=[sp.floor(ordered[0])-1,sp.ceiling(ordered[-1])+1]
            for a,b in zip(ordered,ordered[1:]):
                scale=1
                while (sp.floor(a*scale)+1)/scale>=b:
                    scale*=2
                sectors.append((sp.floor(a*scale)+1)/scale)
        for a in [v for v in ordered if v.is_Rational]+sectors+[v for v in ordered if not v.is_Rational]:
            found=lift({**z,t:a})
            if found is not None:
                return found
        return None
    return lift({})


def exact_twin(factors,sites,weights,field='real'):
    """Return an exact rival of size <=k or None on completed exclusion."""
    g = Group(factors)
    signal = _signal(g, sites, weights)
    s, weights = tuple(signal), tuple(signal.values())
    fast=analyze(g.ns,s,weights,field,complete_witness=False)
    w=tuple(scalar(v,"weight") for v in weights)
    if fast['twin'] is not None:
        return fast['twin']
    if fast['status']=='guaranteed' or not s:
        return None
    pts=list(g.points())
    cc=field=='complex'
    def data(points,vals):
        out={}
        for i,a in zip(points,vals):
            for j,b in zip(points,vals):
                h=g.minus(j,i)
                out[h]=out.get(h,0)+a*sp.conjugate(b)
        return out
    target=data(s,w)
    k=len(s)
    power=target[g.zero]
    re=sp.symbols(f'r0:{k}',real=True)
    im=sp.symbols(f'i1:{k}',real=True) if cc else ()
    vec=[a+sp.I*b for a,b in zip(re,(0,)+im)] if cc else list(re)
    from itertools import chain
    for t in chain([s],((g.zero,)+a for a in combinations(pts[1:],k-1)
                          if set((g.zero,)+a)!=set(s))):
        dt=data(t,vec)
        if any(h not in dt and scalar(v)!=0 for h,v in target.items()):
            continue
        polys=set()
        for h in dt.keys()|target.keys():
            z=sp.expand(dt.get(h,0)-target.get(h,0))
            polys.update(z.as_real_imag())
        if not cc:
            polys.add(sum(re)-sum(w))
        neq=set()
        for dest,rev in product(t,[False,True]):
            m={g.plus(dest,g.minus(s[0],j) if rev else g.minus(j,s[0])):
               sp.conjugate(v) if rev else v for j,v in zip(s,w)}
            if set(m)==set(t):
                dot=sum(sp.conjugate(m[j])*v for j,v in zip(t,vec))
                neq.add(sp.expand(power**2-dot*sp.conjugate(dot)))
        z=sample(list(polys-{0}),list(neq),re+im)
        if z is not None:
            out={j:v.subs(z) for j,v in zip(t,vec)}
            return {j:v for j,v in out.items() if _sign(sp.expand(v*sp.conjugate(v)))}
    return None
