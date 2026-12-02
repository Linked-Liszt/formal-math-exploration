"""Exact sparse periodic identifiability tests. Sites are tuples of residues.
Weights are integers, fractions or SymPy Gaussian rationals (no floats).
Group operations take canonical residue tuples. The intrinsic comparator accepts exact algebraic weights. Analysis takes nonzero rational or Gaussian-rational weights.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb
import sympy as sp
if __package__:
    from .scalars import scalar, integer, _flag
else:
    from scalars import scalar, integer, _flag


YES = 'guaranteed'
GEN = 'guaranteed generically'
NO = 'known failure'
UNKNOWN = 'undecided'


class Group:
    def __init__(self,factors):
        self.ns=tuple(integer(n,"cyclic order") for n in factors)
        if not self.ns or any(type(n)!=int or n<1 for n in self.ns):
            raise ValueError('Expected nonempty positive cyclic orders')
        self.zero=(0,)*len(self.ns)

    def _site(self, point):
        values = tuple(integer(v, "site index") for v in point)
        if len(values) != len(self.ns) or any(v < 0 or v >= n for v,n in zip(values,self.ns)):
            raise ValueError("site must contain one canonical residue per axis")
        return values

    def plus(self,x,y):
        return self._plus(self._site(x), self._site(y))

    def _plus(self,x,y):
        return tuple((a+b)%n for a,b,n in zip(x,y,self.ns))

    def minus(self,x,y):
        return self._minus(self._site(x), self._site(y))

    def _minus(self,x,y):
        return tuple((a-b)%n for a,b,n in zip(x,y,self.ns))

    def points(self):
        return product(*(range(n) for n in self.ns))

    def check(self,sites):
        s=tuple(self._site(pt) for pt in sites)
        if len(set(s))!=len(s):
            raise ValueError('Expected distinct canonical grid coordinates')
        return s

    def cyclic(self,u):
        u=self._site(u)
        out=[self.zero]
        x=u
        while x!=self.zero:
            out.append(x)
            x=self._plus(x,u)
        return frozenset(out)


def _signal(g, sites, weights):
    sites = g.check(sites)
    values = tuple(scalar(v, "weight") for v in weights)
    if len(values) != len(sites):
        raise ValueError("weights must have one entry per site")
    return dict(zip(sites, values))


def equivalent(g,x,y):
    x, y = ({k:v for k,v in _signal(g,m,m.values()).items() if v} for m in (x,y))
    if len(x)!=len(y):
        return False
    if not x:
        return True
    i=next(iter(x))
    for j in y:
        for rev in (False,True):
            transformed={g._plus(j,g._minus(i,k) if rev else g._minus(k,i)):
                         sp.conjugate(v) if rev else v for k,v in x.items()}
            if transformed.keys()!=y.keys():
                continue
            phase=sp.cancel(y[j]/transformed[j])
            if scalar(phase*sp.conjugate(phase)-1)==0 and all(
                    scalar(y[k]-phase*v)==0 for k,v in transformed.items()):
                return True
    return False


def coset_plan(g,s,subgroups,complex_weights=False):
    """Proved failure templates. Return subgroup, full blocks and partial block."""
    complex_weights = _flag(complex_weights, "complex_weights")
    S=set(g.check(s))
    for subgroup in subgroups:
        H = frozenset(g.check(subgroup))
        if len(H)<2:
            continue
        blocks={frozenset(g._plus(x,h) for h in H) for x in S}
        full={b for b in blocks if b<=S}
        part=blocks-full
        if not full or len(part)>1:
            continue
        if not part and len(H)>2:
            return 'channel',H,full,None,None
        if not part:
            if complex_weights:
                return "phase",H,full,None,None
            continue
        block=next(iter(part))
        t=S&block
        for a in t:
            for b in t:
                c=g._plus(a,b)
                if {g._minus(c,j) for j in t}==t and any(
                        g._plus(u,u)!=g.zero for u in (g._minus(i,a) for i in t)):
                    return 'filter',H,full,block,c
        # Reflection on quotient means, corrected at the partial block.
        a=next(iter(t))
        c=g._plus(a,a)
        flip=lambda block:frozenset(g._minus(c,j) for j in block)
        if {flip(b) for b in full}==full and any(flip(b)!=b for b in full):
            return 'mean',H,full,block,c
    return None


def transform(g,x,plan):
    x = _signal(g, x, x.values())
    kind,H,full,partial,c=plan
    H = frozenset(g.check(H))
    full = {frozenset(g.check(block)) for block in full}
    partial = None if partial is None else frozenset(g.check(partial))
    c = None if c is None else g._site(c)
    if kind=='mean':
        m=lambda b:sum(x.get(j,0) for j in b)/len(H)
        z=m(partial)
        phase=z/sp.conjugate(z) if z else 1
        y=x.copy()
        for b in full:
            delta=phase*sp.conjugate(m({g._minus(c,j) for j in b}))-m(b)
            y.update({j:sp.cancel(x[j]+delta) for j in b})
        return y
    if kind=='phase':
        return {j:sp.I*x[j]+(1-sp.I)*sum(x[k] for k in b)/len(b) for b in full for j in b}
    if kind=='channel':
        return {j:2*sum(x[k] for k in b)/len(b)-x[j] for b in full for j in b}
    # Solve convolution B*f = conjugate-reflected B exactly over Q(i).
    a=next(iter(partial))
    hs=sorted(H)
    M=sp.Matrix([[x.get(g._minus(g._plus(a,h),u),0) for u in hs] for h in hs])
    if scalar(M.det())==0:
        return None
    rhs=sp.Matrix([sp.conjugate(x.get(g._minus(c,g._plus(a,h)),0)) for h in hs])
    f=M.inv()*rhs
    return {j:sp.cancel(sum(f[i]*x.get(g._minus(j,h),0) for i,h in enumerate(hs)))
            for b in full|{partial} for j in b}


def _klein_twin(g,x):
    # Reflect two oriented sides of the closed Fourier quadrilateral.
    a,b,c=x
    pts=[a,b,c,g._plus(a,g._minus(b,c))]
    H=sp.Matrix([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]])
    w=H*sp.Matrix([x.get(j,0) for j in pts])
    for i,j in combinations(range(4),2):
        t=H[i,3]*w[i]+H[j,3]*w[j]
        if t:
            z=w.copy()
            for h in (i,j):
                z[h]=sp.cancel(t/sp.conjugate(t)*sp.conjugate(w[h]))
            y=dict(zip(pts,H*z/4))
            y={k:sp.cancel(v) for k,v in y.items() if scalar(v)!=0}
            if not equivalent(g,x,y):
                return y
    return None


def _pair_exchange(g,x):
    """Exchange a vacancy on the standard 2 x 4 mask, also after an intrinsic motion."""
    template=[(0,j) for j in range(4)]+[(1,0)]
    for z in x:
        for sign in (1,-1):
            f=lambda j:g._plus(z,j) if sign==1 else g._minus(z,j)
            sites=list(map(f,template))
            if set(sites)!=set(x):
                continue
            a,b,c,d,v=(x[j] for j in sites)
            A,B,u,w=a+c,b+d,a-c,b-d
            if not A:
                continue
            vnew=u*v/A
            rad=sp.cancel(u*u+w*w+v*v-A*A-vnew*vnew)
            if rad<0:
                continue
            wnew=sp.sqrt(rad)
            y={f((0,0)):A,f((0,1)):(B+wnew)/2,f((0,3)):(B-wnew)/2,
               f((1,0)):(v+vnew)/2,f((1,2)):(v-vnew)/2}
            return {k:a for k,v in y.items() if (a:=scalar(v))!=0}
    return None


def _row_exchange(g,x,alternate=False):
    """Two Klein-quotient row charts of sizes six and seven (real weights)."""
    if g.ns not in ((2,2,3),(2,6)) or len(x) not in (6,7):
        return None
    def key(j):
        return j if g.ns==(2,2,3) else (j[0],j[1]%2,j[1]%3)
    labels={key(j):j for j in g.points()}
    rows=defaultdict(dict)
    for j,v in x.items():
        a,b,t=key(j)
        rows[a,b][t]=v
    profile=sorted(map(len,rows.values()))
    if profile not in ([1,2,3],[1,3,3]):
        return None
    single=next(j for j in rows if len(rows[j])==1)
    col=next(iter(rows[single]))
    eligible=[j for j in rows if j!=single and len(rows[j])==(2 if len(x)==6 else 3)]
    dest=eligible[-1] if alternate else eligible[0]
    if len(x)==6 and col in rows[dest]:
        return None
    keep=next(j for j in rows if j not in (single,dest))
    means={}
    z={}
    for j,r in rows.items():
        a,b,c=(r.get((col+t)%3,sp.S.Zero) for t in range(3))
        means[j]=a+b+c
        z[j]=(a-(b+c)/2,sp.sqrt(3)*(b-c)/2)
    dot=lambda i,j:sum(a*b for a,b in zip(z[i],z[j]))
    candidates=[]
    if means[dest]:
        a=dot(keep,dest)/means[dest]
        b=dot(single,dest)/means[dest]
        total=sum(dot(j,j) for j in rows)-a*a-b*b-means[dest]**2
        twice=2*(dot(keep,single)-a*b)
        if total>=abs(twice):
            plus,minus=sp.sqrt(total+twice),sp.sqrt(total-twice)
            candidates.append({keep:(a,(plus+minus)/2),single:(b,(plus-minus)/2),dest:(means[dest],0)})
    # A prescribed-site twin is available by interchanging the two free
    # imaginary parts even outside the open cross-support branch.
    candidates.append({keep:(z[keep][0],z[dest][1]),dest:(z[dest][0],z[keep][1]),single:z[single]})
    for planes in candidates:
        y={}
        for j,(a,b) in planes.items():
            m=means[j]
            for t,numerator in enumerate([m+2*a,m-a+sp.sqrt(3)*b,m-a-sp.sqrt(3)*b]):
                v=scalar(numerator/3)
                if v!=0:
                    y[labels[j+((t+col)%3,)]]=v
        if len(y)<=len(x) and not equivalent(g,x,y):
            return y
    if len(eligible)>1 and not alternate:
        return _row_exchange(g,x,alternate=True)
    return None


def analyze(factors,sites,weights=None,field='real',complete_witness=True):
    complete_witness = _flag(complete_witness, "complete_witness")
    g=Group(factors)
    s=g.check(sites)
    order = sorted(range(len(g.ns)), key=g.ns.__getitem__)
    if tuple(sorted(g.ns)) != g.ns:
        result = analyze(tuple(g.ns[i] for i in order),
                         [tuple(p[i] for i in order) for p in s],
                         weights, field, complete_witness)
        if result['twin'] is not None:
            inverse = [order.index(i) for i in range(len(order))]
            result['twin'] = {tuple(p[i] for i in inverse): w
                              for p,w in result['twin'].items()}
        return result
    if field not in ('real','complex'):
        raise ValueError('field must be real or physical complex')
    cc=field=='complex'
    k=len(s)
    x=None
    if weights is not None:
        x = _signal(g, s, weights)
        w = tuple(x.values())
        if len(w)!=k or any(not (v.as_real_imag()[0].is_Rational and v.as_real_imag()[1].is_Rational)
                              or v==0 or (not cc and not v.is_real) for v in w):
            raise ValueError('Expected one nonzero exact rational weight (Gaussian rational for complex) per site')
    pairs={ (a,b):min(g._minus(a,b),g._minus(b,a)) for a,b in combinations(s,2)}
    counts=Counter(pairs.values())
    half={h for h in counts if g._plus(h,h)==g.zero}
    D=len(counts)+int(bool(s))
    e=comb(k,2)-len(counts)
    known=support=UNKNOWN
    reason=[]
    y=None
    if k<=1:
        known=support=YES
    elif k==2:
        known=NO if cc and half else YES
        support=GEN if cc and half else YES
    elif D>k and k<=4:
        support=GEN
        directed=2*D-1-len(half)
        known=NO if cc and len(half)>=2 and directed<=2*k-1 else GEN
        reason.append('small-support theorem')
        if k==3 and known==NO and x is not None:
            y=_klein_twin(g,x)
    elif not half and k>=3*e+3:
        known=support=GEN
        reason.append('collision tolerance')
    # Full-support odd-cycle certificate (stronger: every input).
    adj={i:[] for i in s}
    for (a,b),h in pairs.items():
        if counts[h]==1 and not (cc and h in half):
            adj[a].append(b)
            adj[b].append(a)
    if s:
        colors={s[0]:0}
        todo=[s[0]]
        odd=False
        while todo:
            a=todo.pop()
            for b in adj[a]:
                if b in colors:
                    odd |= colors[b]==colors[a]
                else:
                    colors[b]=1-colors[a]
                    todo.append(b)
        if odd and len(colors)==k:
            known=YES
            reason.append('connected odd-cycle singleton graph')
    if k>=3 and all(n in (1,2) for n in g.ns) and not cc:
        periods=[g._minus(i,s[0]) for i in s if {g._plus(j,g._minus(i,s[0])) for j in s}==set(s)]
        support=GEN
        if known!=YES:
            known=NO if len(periods)>=4 else GEN
        if known==NO and x is not None:
            plan=coset_plan(g,s,[frozenset(periods)])
            y=transform(g,x,plan)
        reason.append('real Walsh signs')
    if k>=5:
        # A qualifying cyclic H contains an occupied full coset, hence its
        # generator is an observed difference. Skip impossible orders early.
        from math import gcd,lcm
        subs={g.cyclic(u) for u in counts
              if lcm(*(n//gcd(i,n) for i,n in zip(u,g.ns)))<=k}
        if len(g.ns)==3 and len(set(g.ns))==1 and sp.isprime(g.ns[0]) and g.ns[0]**2<=k:
            subs.update(frozenset(g._plus(a,b) for a in h for b in j)
                        for h,j in combinations(tuple(subs),2))
        plan=coset_plan(g,s,sorted(subs,key=lambda h:(len(h),sorted(h))),cc)
        if plan:
            known=NO
            reason.append(plan[0])
            if x is not None:
                y=transform(g,x,plan)
        for H in subs:
            blocks={frozenset(g._plus(j,h) for h in H) for j in s}
            full={b for b in blocks if b<=set(s)}
            part=blocks-full
            if not full or len(part)!=1:
                continue
            b=next(iter(part))
            t=b&set(s)
            a=next(iter(t))
            c=g._plus(a,a)
            rival=set().union(*full)|{g._minus(c,j) for j in t}
            indicator=lambda mask:{j:sp.S.One for j in mask}
            if not equivalent(g,indicator(s),indicator(rival)):
                support=NO
                reason.append('cross-support filter')
                if x is not None:
                    changed=transform(g,x,('cross',H,full,b,c))
                    if changed is not None:
                        y=changed
                break
        for H in subs:
            if len(H)==3:
                blocks={frozenset(g._plus(i,h) for h in H) for i in s}
                sparse=[b for b in blocks if not b<=set(s)]
                if len(sparse)==1 and len(set(s)&sparse[0])==2 and len(blocks)>=2:
                    hole=sparse[0]
                    orbit=set()
                    anchor=next(iter(hole))
                    for dest in s:
                        for rev in (False,True):
                            motion=lambda j:g._plus(dest,g._minus(anchor,j) if rev else g._minus(j,anchor))
                            if {frozenset(map(motion,b)) for b in blocks}==blocks:
                                orbit.add(frozenset(map(motion,hole)))
                    if blocks-orbit:
                        support=NO
                        reason.append('movable three-site vacancy')
        for H in subs:
            p=len(H)
            if len(g.ns)!=2 or g.ns!=(p,p) or p<7 or not sp.isprime(p):
                continue
            blocks={frozenset(g._plus(i,h) for h in H) for i in s}
            if len(blocks)!=3 or any(len(b-set(s))!=1 for b in blocks):
                continue
            reps=[next(iter(b)) for b in blocks]
            quot={frozenset(g._plus(g._minus(a,b),h) for h in H) for a in reps for b in reps}
            if len(quot)==7:
                known=support=NO
                reason.append('three punctured parallel lines')
                if x is not None:
                    candidate={j:sp.cancel(2*sum(x.get(i,0) for i in b)/p-x.get(j,0))
                               for b in blocks for j in b}
                    candidate={j:v for j,v in candidate.items() if v}
                    if len(candidate)<=k and not equivalent(g,x,candidate):
                        y=candidate
        # Equal block means give a particularly simple rational vacancy twin.
        if x is not None:
            for H in subs:
                if len(H)!=3:
                    continue
                blocks={frozenset(g._plus(i,h) for h in H) for i in s}
                v={j:sp.cancel(2*sum(x.get(i,0) for i in b)/3-x.get(j,0)) for b in blocks for j in b}
                v={j:z for j,z in v.items() if z}
                if len(v)<=k and not equivalent(g,{i:sp.Integer(1) for i in s},{i:sp.Integer(1) for i in v}):
                    y=v
                    reason.append('explicit different-support witness at these weights')
                    break
    if g.ns==(2,4) and k==5 and any(
            {g._plus(z,j) for j in [(0,i) for i in range(4)]+[(1,0)]}==set(s) for z in s):
        support=NO
        known=NO if cc else GEN
        reason.append('five-site vacancy exchange')
        if x is not None and not cc:
            y=_pair_exchange(g,x)
    if not cc and x is not None:
        changed=_row_exchange(g,x)
        if changed is not None:
            y=changed
            reason.append('Eisenstein row coordinates')
    if y is not None:
        y={j:a for j,v in y.items() if (a:=scalar(v))!=0}
        if len(y)>k or equivalent(g,x,y):
            y=None
    if D>k and UNKNOWN in (known,support):
        if __package__:
            from .tables import lookup
        else:
            from tables import lookup
        cols=lookup(g,s,D)
        def tab(column):
            code=cols.get(field+'_'+column)
            return GEN if code=='yes' else NO if code in ('no','channel','filter','mean') else UNKNOWN
        if known==UNKNOWN:
            known=tab('known')
        if support==UNKNOWN:
            support=tab('sites')
        if cols:
            reason.append('affine table')
    status=NO if NO in (known,support) else YES if known==support==YES else (
        GEN if UNKNOWN not in (known,support) else UNKNOWN)
    if complete_witness and x is not None and y is None and status==NO:
        if __package__:
            from .exact import exact_twin
        else:
            from exact import exact_twin
        y=exact_twin(g.ns,s,tuple(x.values()),field)
    return dict(D=D,collisions=e,known=known,support=support,status=status,
                reason=reason,twin=y)
