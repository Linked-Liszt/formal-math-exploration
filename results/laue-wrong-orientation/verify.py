"""Exact verifier. From the repository root run
lean/capped.sh -m 8G python3 results/laue-wrong-orientation/verify.py
Standard library. About 13 seconds and under 32 MiB on the research machine.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, permutations
from math import gcd, isqrt, prod
from pathlib import Path


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def cross(u, v):
    a,b,c = u
    x,y,z = v
    return b*z-c*y, c*x-a*z, a*y-b*x


def primitive(h):
    g = gcd(*h)
    return tuple(x//g for x in h)


def height(h, kind):
    x,y,z = h
    ok = kind == 'P' or (kind == 'I' and (x+y+z)%2 == 0) or (
        kind == 'F' and x%2 == y%2 == z%2)
    return dot(h,h)*(1 if ok else 4)


def directions(M):
    r = isqrt(M)
    return [h for h in product(range(-r,r+1), repeat=3)
            if h>(0,0,0) and gcd(*h)==1 and dot(h,h)<=M]


def matrix(q):
    a,b,c,d = q
    rows = ((a*a+b*b-c*c-d*d,2*(b*c-a*d),2*(b*d+a*c)),
            (2*(b*c+a*d),a*a-b*b+c*c-d*d,2*(c*d-a*b)),
            (2*(b*d-a*c),2*(c*d+a*b),a*a-b*b-c*c+d*d))
    g = gcd(*(x for row in rows for x in row))
    return tuple(tuple(x//g for x in row) for row in rows), dot(q,q)//g


def matrix_key(rows):
    # Extract a quaternion proportional to the rotation from its scaled matrix.
    (a,b,c),(d,e,f),(g,h,i) = rows
    s = isqrt(a*a+b*b+c*c)
    q = (s+a+e+i,h-f,c-g,d-b)
    if not any(q):  # half turn; any nonzero column of R+I is its axis
        axis = next(v for v in ((a+s,d,g),(b,e+s,h),(c,f,i+s)) if any(v))
        q = (0,*axis)
    return tuple(sorted(map(abs,primitive(q)), reverse=True))


def pair_matrix(h,v,k,l):
    # h and v have squared length n; k and l have squared length m.
    n,m = dot(h,h),dot(k,k)
    ratio = F(n,m)
    a,b = isqrt(ratio.numerator), isqrt(ratio.denominator)
    u,w = cross(h,v),cross(k,l)
    d1,d2 = cross(v,u),cross(u,h)
    return tuple(tuple(a*b*(k[i]*d1[j]+l[i]*d2[j])+a*a*w[i]*u[j]
                       for j in range(3)) for i in range(3))


def rational_seeds(H):
    shells = defaultdict(list)
    for h in H:
        shells[dot(h,h)].append(h)
    buckets = defaultdict(lambda:defaultdict(list))
    for n,points in shells.items():
        for h in points:
            if tuple(sorted(map(abs,h),reverse=True))!=h:
                continue
            for v in points:
                if v==h:
                    continue
                t = dot(h,v)
                group = buckets[n][F(abs(t),n)]
                group.append((h, v if t>=0 else tuple(-x for x in v)))
    keys = set()
    for n,angles in buckets.items():
        for m,others in buckets.items():
            if m<n or isqrt(n*m)**2!=n*m:
                continue
            for angle in angles.keys() & others.keys():
                for h,v in angles[angle]:
                    for k,l in others[angle]:
                        # representatives under signed permutations incl inversion.
                        # axial reflection may reverse both target vectors;
                        # R and - on the matched plane need not be equivalent.
                        for sign in (1,-1):
                            for rel in ((1,-1) if not angle else (1,)):
                                K=tuple(sign*x for x in k)
                                L=tuple(sign*rel*x for x in l)
                                keys.add(matrix_key(pair_matrix(h,v,K,L)))
    return keys


def shell_bound(H):
    ns = {dot(h,h) for h in H}
    return sum(isqrt(n*m)**2==n*m for n in ns for m in ns)


def scores(H,q):
    rows,s = matrix(q)
    hist = {kind:Counter() for kind in 'PIF'}
    for x,y,z in H:
        w=primitive(tuple(a*x+b*y+c*z for a,b,c in rows))
        norm=dot(w,w)
        if norm>100:
            continue
        for kind in hist:
            t=max(height((x,y,z),kind), height(w,kind))
            if t<=100:
                hist[kind][t]+=1
    return hist


def plane_max(points):
    if len(points)<2:
        return len(points)
    best=0
    for h in points:
        if h!=tuple(sorted(map(abs,h),reverse=True)):
            continue
        counts=Counter()
        for v in points:
            if v!=h:
                w=primitive(cross(h,v))
                counts[max(w,tuple(-x for x in w))]+=1
        best=max(best,max(counts.values())+1)
    return best


def rational_tables(H,keys):
    best={kind:[[0,0] for m in range(101)] for kind in 'PIF'}
    types={kind:[set() for m in range(101)] for kind in 'PIF'}
    for q in keys:
        s=matrix(q)[1]
        if s==1:
            continue
        category=int(s!=3)
        for kind,hist in scores(H,q).items():
            ct=0
            for m in range(1,101):
                ct+=hist[m]
                row=best[kind][m]
                if category and ct>=row[1]:
                    if ct>row[1]:
                        types[kind][m].clear()
                    types[kind][m].add(str(s))
                row[category]=max(row[category],ct)
    return best,types


def signed_square(u,v):
    t=dot(u,v)
    return F(t*abs(t),dot(u,u)*dot(v,v))


def signature(h,v,w):
    coordinates=tuple(signed_square(u,w) for u in (h,v,cross(h,v)))
    return max(coordinates,tuple(-x for x in coordinates))


def radical(r):
    # sqrt(r) as a rational multiple of the square root of a squarefree integer
    n=r.numerator*r.denominator
    f=1
    for d in range(2,isqrt(n)+1):
        while n%(d*d)==0:
            n//=d*d
            f*=d
    return n,F(f,r.denominator)


@lru_cache(None)
def irr_key(h,v,k,l):
    u,w=cross(h,v),cross(k,l)
    e,f=cross(v,u),cross(u,h)
    r,t=F(dot(h,h),dot(k,k)),F(dot(v,v),dot(l,l))
    radicals=[radical(x) for x in (r,t,r*t)]
    # Encode all entries by IDs for signed radical combinations. Canonical
    # ordering only needs to be consistent across equivalent matrices.
    A=[]
    for i in range(3):
        row=[]
        for j in range(3):
            z=Counter()
            for (d,b),n in zip(radicals,(k[i]*e[j],l[i]*f[j],w[i]*u[j])):
                z[d]+=b*n/dot(u,u)
            positive=tuple(sorted((d,x) for d,x in z.items() if x))
            negative=tuple((d,-x) for d,x in positive)
            key=min(positive,negative)
            if key not in ENTRY_IDS:
                ENTRY_IDS[key]=len(ENTRY_IDS)
            row.append(ENTRY_IDS[key]*(1 if key==positive else -1))
        A.append(row)
    keys=[]
    for mat in (A,list(zip(*A))):
        for order in permutations(range(3)):
            for signs in product((1,-1),repeat=2):
                sign=(1,*signs)
                rows=[]
                for row in mat:
                    v1=tuple(row[p]*s for p,s in zip(order,sign))
                    rows.append(min(v1,tuple(-x for x in v1)))
                keys.append(tuple(sorted(rows)))
    return min(keys)


ENTRY_IDS={():0}
IRR_REPS={}


def irr_label(frame):
    key=irr_key(*frame)
    if key not in IRR_REPS:
        IRR_REPS[key]=(f'J{len(IRR_REPS)+1}',frame)
    return IRR_REPS[key][0]


def all_pairs(points):
    # Independent source and target cube symmetries place first oriented
    # vectors in the sorted octant up to sign; include both target signs.
    frames=defaultdict(list)
    for h in points:
        if h!=tuple(sorted(map(abs,h),reverse=True)):
            continue
        for v in points:
            if v!=h:
                for sign in (-1,1):
                    V=tuple(sign*x for x in v)
                    frames[signed_square(h,V)].append((h,V))
    # Every nonempty list admits a generic one-hit rotation outside both classes.
    best=[0,int(bool(points))]
    types=[set(),{'one line'} if points else set()]
    for group in frames.values():
        signatures={pair:{signature(*pair,w) for w in points} for pair in group}
        for i,(h,v) in enumerate(group):
            for k,l in group[i:]:
                for sign in (1,-1):
                    # Simultaneous sign flip negates the two in-plane coordinates.
                    target=signatures[k,l]
                    if sign<0:
                        target={max((-x,-y,z),(x,y,-z)) for x,y,z in target}
                    ct=len(signatures[h,v] & target)
                    if ct<min(best):
                        continue
                    K=tuple(sign*x for x in k)
                    L=tuple(sign*x for x in l)
                    rational=all(isqrt(n*m)**2==n*m for n,m in (
                        (dot(h,h),dot(k,k)),(dot(v,v),dot(l,l))))
                    if rational:
                        r=F(dot(h,h),dot(k,k))
                        t=F(dot(v,v),dot(l,l))
                        a,b=isqrt(r.numerator),isqrt(r.denominator)
                        c,d=isqrt(t.numerator),isqrt(t.denominator)
                        u,w=cross(h,v),cross(K,L)
                        e,f=cross(v,u),cross(u,h)
                        rows=tuple(tuple(a*d*K[i]*e[j]+b*c*L[i]*f[j]+a*c*w[i]*u[j]
                                         for j in range(3)) for i in range(3))
                        q=matrix_key(rows)
                        s=matrix(q)[1]
                        if s==1:
                            continue
                        label=str(s)
                    else:
                        s=0
                        label=(h,v,K,L)
                    j=int(s!=3)
                    if ct>best[j]:
                        best[j]=ct
                        types[j]=set()
                    if ct==best[j]:
                        types[j].add(label)
    types[1]={irr_label(x) if isinstance(x,tuple) else x for x in sorted(types[1],key=str)}
    return best,types

def finite():
    H=directions(100)
    keys=rational_seeds(H)
    best,types=rational_tables(H,keys)
    table=[]
    for kind in 'PIF':
        prev=None
        for m in range(1,101):
            pts=tuple(h for h in H if height(h,kind)<=m)
            if pts!=prev:
                prev=pts
                twin,other=best[kind][m]
                labels=types[kind][m]
                if not pts:
                    labels=set()
                elif max(plane_max(pts)+1,shell_bound(pts))>=other:
                    (t,o),(_,labs)=all_pairs(pts)
                    assert t<=twin and o>=other
                    other,labels=o,labs
                    if o==1:
                        labels={'one'}
                row=(len(pts),twin,other,','.join(sorted(labels)) or '-')
            table.append((kind,m,*row))
    return table


def valuation_law(p,a):
    den=1-F(1,p**3)
    tails=[F(1)]
    for t in range(1,2*a+1):
        if t<=a:
            tails.append((1-F(1,p*p))/(p**t*den))
        else:
            tails.append((1-F(1,p))/(p**(2*t-a)*den))
    tails.append(F(0))
    return {F(p)**(t-a):tails[t]-tails[t+1] for t in range(2*a+1)}


def limit(s):
    factors=[]
    p=2
    while s>1:
        a=0
        while s%p==0:
            s//=p
            a+=1
        if a:
            law=valuation_law(p,a)
            assert sum(law.values())==1
            assert all(law[1/r]==mass*r**3 for r,mass in law.items())
            assert sum(mass*min(1,r**3) for r,mass in law.items())==F(1,p**a)
            factors.append(law.items())
        p+=1
    return sum(prod(mass for r,mass in choices)*min(1,prod(r for r,mass in choices)**3)
               for choices in product(*factors))


def empirical():
    H=directions(800)
    print('index quaternion M=800 matches /',len(H),'limit')
    for s in (3,5,7,9,13,15,21,27,33,45,65):
        # All sorted odd-norm primitive quaternion representatives.
        for q in product(range(isqrt(s)+1),repeat=4):
            if q!=tuple(sorted(q,reverse=True)) or gcd(*q)!=1 or dot(q,q)!=s:
                continue
            rows,den=matrix(q)
            assert den==s
            ct=0
            for h in H:
                w=tuple(dot(row,h) for row in rows)
                g=gcd(*w)
                assert s*s%g==0
                k=tuple(i//g for i in w)
                assert dot(k,k)*g*g==s*s*dot(h,h)
                assert sorted(i%2 for i in h)==sorted(i%2 for i in k)
                ct+=dot(k,k)<=800
            print(s,q,ct,limit(s))



def table_text(rows):
    by_kind={k:{m:(n,t,u,l) for kind,m,n,t,u,l in rows if kind==k} for k in 'PIF'}
    lines=['| M | P | I | F |','|---:|:---|:---|:---|']
    start=1
    for m in range(1,101):
        if m<100 and all(by_kind[k][m]==by_kind[k][m+1] for k in 'PIF'):
            continue
        rng=str(m) if start==m else f'{start}–{m}'
        cells=[]
        for k in 'PIF':
            n,t,u,l=by_kind[k][m]
            cells.append(f'{n} / {t} / {u} ({l})' if n else 'empty')
        lines.append('| '+' | '.join([rng,*cells])+' |')
        start=m+1
    return '\n'.join(lines)


def extra_checks():
    # Independent finite local count using the content of the Smith diagonal.
    for p,a in ((3,1),(5,1),(3,2),(7,1)):
        mod=p**(2*a)
        # Compress each coordinate by gcd with the modulus before taking triples.
        weights=Counter(gcd(i,mod) for i in range(mod))
        masses=Counter()
        for x,y,z in product(weights,repeat=3):
            if gcd(x,y,z)%p:
                g=gcd(x,p**a*y,p**(2*a)*z,mod)
                masses[F(g,p**a)]+=weights[x]*weights[y]*weights[z]
        total=sum(masses.values())
        assert {r:F(n,total) for r,n in masses.items()}==valuation_law(p,a)
    # Check normal and half-turn quaternion recovery and denominator parity.
    for q in product(range(5),repeat=4):
        if gcd(*q)!=1:
            continue
        rows,s=matrix(q)
        assert s%2 and dot(q,q)//s in (1,2,4)
        assert matrix_key(rows)==tuple(sorted(q,reverse=True))
        assert all(dot(u,v)==int(i==j)*s*s for i,u in enumerate(rows)
                   for j,v in enumerate(rows))
    # Compare the twin enumeration to its four predicted right cosets.
    group=[matrix(q)[0] for q in product((-1,0,1),repeat=4)
           if any(q) and matrix(q)[1]==1]
    assert len(set(group))==24
    twins=set()
    for a,b in product((1,-1),repeat=2):
        R,s=matrix((0,1,a,b))
        for G in group:
            twins.add(tuple(tuple(dot(row,col) for col in zip(*G)) for row in R))
    assert len(twins)==96
    # Independently enumerate all numerator matrices at the small winning
    # indices. A fixed pair of integer rows and the determinant fix the third.
    def multiply(A,B):
        return tuple(tuple(dot(row,col) for col in zip(*B)) for row in A)

    for index,representative in ((3,(0,1,1,1)),(5,(2,1,0,0)),(7,(2,1,1,1))):
        vectors=[v for v in product(range(-index,index+1),repeat=3)
                 if dot(v,v)==index*index]
        matrices=set()
        for h in vectors:
            for v in vectors:
                if dot(h,v):
                    continue
                w=cross(h,v)
                if any(x%index for x in w):
                    continue
                B=(h,v,tuple(x//index for x in w))
                if gcd(*(x for row in B for x in row))==1:
                    matrices.add(B)
        B,s=matrix(representative)
        assert s==index
        assert matrices=={multiply(multiply(g,B),k) for g in group for k in group}
    # The 45-degree example, its plane-plus-axis structure, and its class.
    ez=(0,0,1)
    assert irr_key(ez,(1,0,0),ez,(1,1,0))==irr_key(
        (1,0,0),(-1,-1,0),(-1,-1,0),(0,1,0))
    for m in (2,3,4,10):
        points=directions(m)
        ct=1+sum(height(primitive((x-y,x+y,0)),'P')<=m
                 for x,y,z in points if z==0)
        assert ct=={2:5,3:5,4:5,10:13}[m]
    # Two exact rational matches certify a denominator dividing (1).
    points=directions(20)
    for q in ((3,2,1,1),(4,2,1,0),(0,1,2,3),(1,1,1,1)):
        B,s=matrix(q)
        matches=[]
        for h in points:
            v=tuple(dot(row,h) for row in B)
            k=primitive(v)
            if dot(k,k)<=20:
                b=F(gcd(*v),s).denominator
                for l,d in matches:
                    u=cross(h,l)
                    assert b*d*dot(u,u)%s==0 and b*d*dot(u,u)<=20**3
                matches.append((h,b))
    # A very small rational perturbation of the identity. For M=5,
    # sin(angle/2) < 1/(16*M**4), so all lines are approximate matches.
    m=5
    q=(16*m**4,0,0,1)
    rows,s=matrix(q)
    assert (3*s-sum(rows[i][i] for i in range(3)))*(16*m**4)**2<4*s
    for h in directions(m):
        cosine=F(dot(h,tuple(dot(row,h) for row in rows)),s*dot(h,h))
        assert (1-cosine)/2 < F(1,(16*m**4)**2)
    # Compare independent direct twin counts for all three lists at every cutoff.
    return scores(directions(100),(0,1,1,1))


def main():
    from contextlib import redirect_stdout
    from io import StringIO
    from time import monotonic
    start=monotonic()
    hist=extra_checks()
    rows=finite()
    for kind,m,n,t,u,label in rows:
        assert t==sum(v for j,v in hist[kind].items() if j<=m)
    directory=Path(__file__).resolve().parent
    readme=(directory/'README.md').read_text()
    assert table_text(rows) in readme
    for label,frame in IRR_REPS.values():
        assert f'| {label} | '+ ' | '.join(str(v) for v in frame)+' |' in readme
    buf=StringIO()
    with redirect_stdout(buf):
        empirical()
    assert buf.getvalue().strip() in (directory/'NOTES.md').read_text()
    print('Verified 300 cutoff/list combinations, irrational representatives, local laws,')
    print('twin counts, and all M=800 entries in',round(monotonic()-start,1),'seconds.')


if __name__=='__main__':
    main()
