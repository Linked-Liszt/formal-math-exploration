"""Exact finite scan diagnostics. Supply Gaussian-rational coefficients (SymPy I).
Every 'no' includes objects in the original coordinate convention.
"""
from dataclasses import dataclass
from itertools import combinations
from math import gcd
import operator
import sympy as sp


@dataclass
class Verdict:
    status: str
    reason: str
    pair: tuple | None = None


def inputs(n, w, scans):
    n = operator.index(n)
    if n < 1 or len(w) != n:
        raise ValueError("expected a positive size and one probe entry per site")
    w = tuple(sp.expand_complex(sp.sympify(z)) for z in w)
    if any(not all(t.is_Rational for t in z.as_real_imag()) for z in w):
        raise ValueError("use exact Gaussian rationals")
    return w, sorted({operator.index(s) % n for s in scans})


def algebraic_zero(z):
    """Decide zero for an exact algebraic expression, including nested radicals."""
    z = sp.simplify(z)
    if z.is_zero is not None:
        return z.is_zero
    t = sp.Dummy("t")
    return sp.Poly(sp.minpoly(z,t),t).monic().as_expr()==t


def columns(n, w, t, d):
    return [tuple(sp.expand(sp.conjugate(w[(j+d-s)%n])*w[(j-s)%n]) for s in t)
            for j in range(n)]


def vector(n, entries):
    return tuple(entries.get(j,0) for j in range(n))


def invisible(n,j):
    return Verdict("no","unilluminated site",(vector(n,{}),vector(n,{j:1})))


def uniform(n,w,scans, *, algebra=False):
    w,t = inputs(n,w,scans)
    energy = columns(n,w,t,0)
    for j,col in enumerate(energy):
        if not any(col):
            return invisible(n,j)
    if n == 1:
        return Verdict("yes","one nonzero intensity determines the modulus")
    # Normalize the first scan to zero. If a residue class of the probe is empty,
    # the corresponding sites were already detected above.
    stride = gcd(n,*(s-t[0] for s in t))
    if stride > 1:
        base = [w[(1+t[0]-j)%n] for j in range(n)]
        x = vector(n,{j:base[j] for j in range(n) if (j-t[0])%stride==0})
        # Reflection in the exit wave has center 1+t0+s, so it pairs
        # object residues t0 and 1+t0 (mod stride) after adding s=t0.
        y = vector(n,{j:base[j] for j in range(n) if (j-t[0])%stride==1})
        return Verdict("no","scan differences generate a proper subgroup",(x,y))
    for i,j in combinations(range(n),2):
        a,b = energy[i],energy[j]
        k = next(q for q in range(len(t)) if b[q])
        ratio = a[k]/b[k]
        if all(u == ratio*v for u,v in zip(a,b)):
            return Verdict("no","proportional spike intensities",
                           (vector(n,{i:1}),vector(n,{j:sp.sqrt(ratio)})))
        cross = [sp.expand(sp.conjugate(w[(i-s)%n])*w[(j-s)%n]) for s in t]
        c = next((z for z in cross if z),None)
        if c is None:
            h = 1
        elif (2*(i-j))%n == 0 and all(sp.im(z*sp.conjugate(c)) == 0 for z in cross):
            h = sp.I*sp.conjugate(c)
        else:
            continue
        return Verdict("no","unmeasured pair quadrature",
                       (vector(n,{i:h,j:1}),vector(n,{i:-h,j:1})))
    if n%3 == 0:
        d = n//3
        lag = columns(n,w,t,d)
        for start in range(d):
            sites = [start+k*d for k in range(3)]
            null = sp.Matrix([lag[j] for j in sites]).T.nullspace()
            if not null:
                continue
            z = null[0]
            a = sp.expand(sp.prod(z))
            if sp.re(a)==0:
                phase = 1
            elif sp.im(a)==0:
                phase = sp.I
            else:
                phase = sp.root(sp.I*sp.conjugate(a),3)
            h = sp.zeros(3)
            for j in range(3):
                k = (j+1)%3
                h[k,j] = phase*z[j]
                h[j,k] = sp.conjugate(h[k,j])
            j = next(j for j in range(3) if z[j]!=0)
            k = (j+1)%3
            u,v = h[:,k]/sp.conjugate(h[k,j]),h[:,j]
            pair = tuple(vector(n,dict(zip(sites,u+sign*v))) for sign in (1,-1))
            return Verdict("no","singular lag on an order-three coset",pair)
    w0 = (1,1-sp.I,2+sp.I,-sp.I,-1-2*sp.I,1+2*sp.I,2-3*sp.I,3+sp.I,3+2*sp.I,-2+sp.I)
    designs = {4:[((1,1,-sp.I,1-sp.I),(0,1,2))],
               5:[(w0[:5],(0,1,2,3))], 6:[(w0[:6],(0,1,2,3))],
               8:[(w0[:8],(0,1,4,5))]}
    thresholds = {7:4,8:5,9:5,10:6}
    if n==6 and w == w0[:5]+(3+2*sp.I,) and len(t)>=4:
        return Verdict("yes","all four-position scans certified for this probe")
    if n in thresholds and w == w0[:n] and len(t)>=thresholds[n]:
        return Verdict("yes","all scan sets of this size certified for this probe")
    for probe,shifts in designs.get(n,[]):
        if w == probe and any(all((s+h)%n in t for s in shifts) for h in range(n)):
            return Verdict("yes","certified design or scan superset")
    if len(t)==n and all(sp.Matrix(columns(n,w,t,d)).rank()==n for d in range(1,n)):
        return Verdict("yes","off-diagonal lag ranks and spike separation")
    if algebra and 3 <= n <= 10:
        # Optional replay on other probes, using the research certificate backend.
        import sys
        from pathlib import Path
        sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
        try:
            from certificate import certify
            from eight import check
            import nine
        finally:
            sys.path.pop(0)
        parts = [z.as_real_imag() for z in w]
        den = sp.ilcm(*(q.q for pair in parts for q in pair))
        window = [(int(den*a),int(den*b)) for a,b in parts]
        size,degree = {3:(3,3),4:(3,5),5:(4,3),6:(4,3),7:(4,4),8:(5,3),9:(6,3),10:(6,3)}[n]
        for positions in combinations(t,size):
            try:
                if certify(window,positions,degree,lambda _: None):
                    return Verdict("yes","full modular monomial rank")
            except ValueError:
                continue
        if n==9 and len(t)==5:
            try:
                if nine.check(window,t):
                    return Verdict("yes","full modular quartic rank")
            except ValueError:
                pass
        if n==8 and any(all((s+h)%n in t for s in (0,1,4,5)) for h in range(n)):
            try:
                if check(window=window):
                    return Verdict("yes","full modular quintic rank")
            except ValueError:
                pass
    return Verdict("unknown","no uniform certificate matched")


def generic(n,w,scans):
    w,t = inputs(n,w,scans)
    support = {j for j,z in enumerate(w) if z}
    h = len(support)
    interval = h and any((a-1)%n not in support and
                         all((a+j)%n in support for j in range(h)) for a in support)
    if t and 2*h-1 <= n and interval:
        gaps = [b-a for a,b in zip(t,t[1:]+[t[0]+n])]
        if max(gaps)<=h and gaps.count(h)<=1:
            return Verdict("yes","covered connected interval scan with recoverable autocorrelations")
    if n>2 and n%2==0 and h==n//2+1 and interval:
        m = n//2
        opposite = next((s for s in t if (s+m)%n in t),None)
        if opposite is not None:
            a = next(j for j in support if (j-1)%n not in support)
            p = [sp.conjugate(w[(a+j)%n]) for j in range(m+1)]
            c = p[m]*sp.conjugate(p[0])
            equal = sp.Abs(p[0])==sp.Abs(p[m])
            if not equal and sp.im(c**2)!=0:
                return Verdict("yes","two opposite scans separate endpoint quadratures and root flips")
            if len(t)==2 and equal:
                x = tuple(sp.Integer(j+1) for j in range(n))
                y = [None]*n
                for s in t:
                    for j in range(m+1):
                        partner = sp.conjugate(x[(s+a+m-j)%n]*p[m-j])/p[j]
                        y[(s+a+j)%n] = sp.cancel(partner)
                return Verdict("no","conjugate-reversed exit waves agree at both endpoints",(x,tuple(y)))
            if len(t)==2:
                u = uniform(n,w,t)
                return Verdict("no","dependent endpoint quadratures leave fewer than 2n independent intensities",u.pair)
    patches = [{j for j in range(n) if w[(j-s)%n]} for s in t]
    for j in range(n):
        if not any(j in p for p in patches):
            return Verdict("no","unilluminated site",((1,)*n,tuple(2 if k==j else 1 for k in range(n))))
    reached = {0}
    for _ in range(n):
        for patch in patches:
            if reached & patch:
                reached.update(patch)
    if len(reached)<n:
        return Verdict("no","independent phases on disconnected components",
                       ((1,)*n,tuple(1 if j in reached else -1 for j in range(n))))
    if n>1 and len(t)==1:
        p = [sp.conjugate(w[(j-t[0])%n]) for j in range(n)]
        x = tuple((j+1)/p[j] for j in range(n))
        y = tuple((n-j)/p[j] for j in range(n))
        return Verdict("no","independent detector phases for a single full mask",(x,y))
    if n==2:
        return uniform(n,w,t)
    # Choose an unwrapping of the probe of span at most (n+1)/2.
    for a in support:
        length = 1 + max((j-a)%n for j in support)
        if length == 1 or 2*length-1>n:
            continue
        # Another patch constrains one endpoint magnitude to a finite set.
        # Its opposite endpoint can vary independently of that other patch.
        def pinned(s):
            left,right = (a+s)%n,(a+s+length-1)%n
            return any((left in p) != (right in p) for p in patches)
        if all(pinned(s) for s in t):
            return Verdict("yes","finite overlap constraint at an endpoint of every patch")
    u = uniform(n,w,t)
    if u.status == "yes":
        return u
    if len(t)==n:
        # Recovering lag zero pins every modulus, and complete lag diagonals
        # generate enough edges to synchronize all nonzero entries.
        full = [d for d in range(n) if sp.Matrix(columns(n,w,t,d)).rank()==n]
        if 0 in full and gcd(n,*full)==1:
            return Verdict("yes","magnitude and generating difference lags recovered")
    return Verdict("unknown","no generic certificate matched")
