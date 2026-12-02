"""Exact cubic Laue overlap tables and detector certificates. Run under
lean/capped.sh -m 8G. Standard library only, under 0.5 GiB on the supplied grid.
See README for the separate table, physical and angular-tolerance commands.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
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


# Core vector, shell-frame, and valuation routines adapted from the reviewed
# equal-cutoff verifier. All score computations use integers.
from time import monotonic
import argparse


def shells(points):
    bins = defaultdict(lambda: defaultdict(list))
    for h in points:
        if sorted_octant(h):
            n = dot(h,h)
            for v in points:
                if v != h and dot(v,v) == n:
                    t = dot(h,v)
                    bins[n][F(abs(t), n)].append((h,v if t>=0 else neg(v)))
    return bins


def neg(v):
    return tuple(-x for x in v)


def sorted_octant(v):
    return v == tuple(sorted(map(abs,v), reverse=True))


def seeds(A,B):
    src, tgt = shells(A), shells(B)
    keys = set()
    for n, source in src.items():
        for m,target in tgt.items():
            if isqrt(n*m)**2 != n*m:
                continue
            for ang in source.keys() & target.keys():
                for h,v in source[ang]:
                    for k,l in target[ang]:
                        for K,L in [(k,l),(neg(k),neg(l))] + (
                                [(k,neg(l)),(neg(k),l)] if not ang else []):
                            keys.add(matrix_key(pair_matrix(h,v,K,L)))
    return keys


def ht(x,y,z, n, kind):
    if kind=='P' or (kind=='I' and (x+y+z)%2==0) or (
            kind=='F' and (x%2==y%2==z%2)):
        return n
    return 4*n


def rat_table(keys, pts, cells):
    # For each slope, a hit is active on an integer suffix of source cutoffs.
    best = {c:[0,0] for c in cells}
    last = max(m2 for k,m,m2 in cells)
    bykind = {k: sorted((m,M) for K,m,M in cells if k==K) for k in 'PIF'}
    # Large denominators rarely send more than a few short lines to short lines.
    for key in keys:
        for q in (key,(-key[0],*key[1:])):
            rows,s = matrix(q)
            if s==1:
                continue
            (a,b,c),(d,e,f),(i,j,k) = rows
            hits = []
            for x,y,z,n in pts:
                X,Y,Z = a*x+b*y+c*z,d*x+e*y+f*z,i*x+j*y+k*z
                g=gcd(X,Y,Z)
                N=n*s*s//(g*g)
                if N<=last:
                    hits.append((x,y,z,n,X//g,Y//g,Z//g,N))
            cat=int(s!=3)
            for kind,entries in bykind.items():
                viable=[(m,M) for m,M in entries if best[kind,m,M][cat]<len(hits)]
                if not viable:
                    continue
                heights=[(ht(x,y,z,n,kind),ht(X,Y,Z,N,kind))
                         for x,y,z,n,X,Y,Z,N in hits]
                for m,M in viable:
                    count=sum(u<=m and v<=M for u,v in heights)
                    best[kind,m,M][cat]=max(best[kind,m,M][cat],count)
    return best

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


def signed_square(u,v):
    t=dot(u,v)
    return F(t*abs(t),dot(u,u)*dot(v,v))


def signature(h,v,w):
    coordinates=tuple(signed_square(u,w) for u in (h,v,cross(h,v)))
    return max(coordinates,tuple(-x for x in coordinates))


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



def anchors(points):
    result={}
    for h in points:
        if sorted_octant(h):
            layers=defaultdict(list)
            for v in points:
                if v!=h:
                    ang=signed_square(h,v)
                    layers[abs(ang)].append(v if ang>=0 else neg(v))
            result[h]=layers
    return result


def fallback(A,B,best):
    # Seek strict improvements only. For a fixed signed anchor match, each
    # angular layer contributes at most min(source size, target size) hits.
    if not A or not B:
        return 0
    best=max(1,best)
    targets=anchors(B)
    for h,src in anchors(A).items():
        for k,tgt in targets.items():
            common=src.keys() & tgt.keys()
            remaining=1+sum(min(len(src[t]),len(tgt[t])) for t in common)
            for t in sorted(common,key=lambda t:max(len(src[t]),len(tgt[t]))):
                if remaining<=best:
                    break
                for v in src[t]:
                    ss={signature(h,v,x) for x in A}
                    for l in tgt[t]:
                        for K in (k,neg(k)):
                            base=l if K==k else neg(l)
                            for L in ((base,) if t else (base,neg(base))):
                                r=F(dot(h,h),dot(K,K))
                                u=F(dot(v,v),dot(L,L))
                                if all(isqrt(z.numerator*z.denominator)**2 ==
                                       z.numerator*z.denominator for z in (r,u)):
                                    # All rational frames, including those missed
                                    # by the shell pigeonhole, must be classified.
                                    a,b=isqrt(r.numerator),isqrt(r.denominator)
                                    c,d=isqrt(u.numerator),isqrt(u.denominator)
                                    U,W=cross(h,v),cross(K,L)
                                    E,Fv=cross(v,U),cross(U,h)
                                    rows=tuple(tuple(a*d*K[i]*E[j]+b*c*L[i]*Fv[j]
                                        +a*c*W[i]*U[j] for j in range(3)) for i in range(3))
                                    if matrix(matrix_key(rows))[1] in (1,3):
                                        continue
                                # Restrict to angular layers possible under this anchor.
                                tg={signature(K,L,k)}
                                for layer in common:
                                    tg.update(signature(K,L,x) for x in tgt[layer])
                                best=max(best,len(ss & tg))
                remaining-=min(len(src[t]),len(tgt[t]))
    return best


def table_markdown(rows):
    tables=[]
    for kind in 'PIF':
        lines=[f'### {kind} spherical list', '',
               '| M | List size | 1× | 1.5× | 2× | 3× | 4× |',
               '|---:|---:|---:|---:|---:|---:|---:|']
        for m in range(1,51):
            cells=[]
            for r in (2,3,4,6,8):
                n,b,u=rows[kind,m,m*r//2]
                cells.append(f'{b}/{u}')
            lines.append('| '+' | '.join([str(m),str(n),*cells])+' |')
        n,b,u=rows[kind,100,150]
        lines.append(f'| 100 | {n} | — | {b}/{u} | — | — | — |')
        tables.append('\n'.join(lines))
    return '\n\n'.join(tables)
def grid():
    return {(k,m,m*r//2) for k in 'PIF' for m in range(1,51)
            for r in (2,3,4,6,8)} | {(k,100,150) for k in 'PIF'}


def finite(cells):
    src=directions(max(m for _,m,_ in cells))
    tgt=directions(max(M for _,_,M in cells))
    keys=seeds(src,tgt) | {(1,1,1,0),(2,1,0,0)}
    print('shell quaternion keys:',len(keys),flush=True)
    best=rat_table(keys,[(*h,dot(h,h)) for h in src],cells)
    @lru_cache(None)
    def points(kind,m):
        return tuple(h for h in tgt if height(h,kind)<=m)
    @lru_cache(None)
    def zone(A):
        return plane_max(A)+1
    done={}
    rows={}
    for k,m,M in sorted(cells):
        A,B=points(k,m),points(k,M)
        t,o=best[k,m,M]
        ns={dot(h,h) for h in A}
        ms={dot(h,h) for h in B}
        cap=sum(isqrt(n*j)**2==n*j for n in ns for j in ms)
        if A and max(zone(A),cap)>o:
            cachekey=(A,B,o)
            if cachekey not in done:
                done[cachekey]=fallback(A,B,o)
            o=done[cachekey]
        rows[k,m,M]=len(A),max(t,o),o
    return rows


def limit(s, x):
    """x = rho^(3/2); rational x gives an exact Fraction."""
    factors = []
    p = 3
    assert s >= 1 and s % 2
    while s > 1:
        a = 0
        while s % p == 0:
            s //= p
            a += 1
        if a:
            factors.append(valuation_law(p,a).items())
        p += 2
    return sum(prod(mass for _,mass in case) *
               min(1,x*prod(r**3 for r,_ in case)) for case in product(*factors))


def sqrt_bounds(q):
    scale = 10**12
    floor = isqrt(q.numerator*scale**2//q.denominator)
    return F(floor,scale), F(floor+1,scale)


def aperture(side, distance):
    width=side/2
    hyp2=distance**2+width**2
    sin_hi=sqrt_bounds(width**2/hyp2)[1]
    cos_lo=sqrt_bounds(distance**2/hyp2)[0]
    cos_az=(distance**2-width**2)/hyp2
    if cos_az<0:
        return sin_hi, F(0)
    low_low=1-(1+sin_hi)*(1-cos_az)/2
    mixed=cos_lo*(1+cos_az)/2
    return sin_hi, min(low_low,mixed)


def clique_cap(points,cos_min):
    """Every set of hits is a clique of this necessary pair-angle graph."""
    edges=[]
    for i,h in enumerate(points):
        bits=0
        for j in range(i+1,len(points)):
            k=points[j]
            if (dot(h,k)*cos_min.denominator)**2 >= (
                    cos_min.numerator**2*dot(h,h)*dot(k,k)):
                bits |= 1<<j
        edges.append(bits)
    best=0
    def extend(mask,size):
        nonlocal best
        best=max(size,best)
        while size+mask.bit_count()>best:
            first=mask & -mask
            mask -= first
            extend(mask & edges[first.bit_length()-1],size+1)
    extend((1<<len(points))-1,0)
    return best


def lab_ray(G,h):
    rows,s=G
    x,y,z=(dot(row,h) for row in rows)
    d=s*s*dot(h,h)
    return d-2*x*x,-2*x*y,-2*x*z,d,x


def physical_hits(points,q,relative,side,distance,a,emin,emax):
    G=matrix(q)
    R,_=matrix(relative)
    result=[]
    for h in points:
        X,Y,Z,d,x=lab_ray(G,h)
        if Z<=0 or 2*distance*max(abs(X),abs(Y))>side*Z:
            continue
        k=primitive(tuple(dot(row,h) for row in R))
        first=F(12398,1000)**2*height(k,'F')*d/(2*a*x)**2
        order=isqrt(emax**2//first)
        if order and order**2*first>=emin**2:
            result.append(h)
    return result


def rotation_boxes(points,side,distance,eps,cap):
    """Certificate over SO(3)/O; no discretization of the true orientation.
    Use integer half-space tests after clearing the box radius denominator."""
    width=side/2
    ratio=width/distance
    w,H=ratio.numerator,ratio.denominator
    todo=[(12,(0,0,0))]
    count=0
    while todo:
        den,center=todo.pop()
        G=matrix((den,*center))
        drift=F(35,den)+2*eps
        num,base=drift.numerator,drift.denominator
        possible=0
        for h in points:
            X,Y,Z,d,_=lab_ray(G,h)
            if (Z*base >= -num*d and
                    (H*max(abs(X),abs(Y))-w*Z)*base <= (H+w)*num*d):
                possible+=1
                if possible>cap:
                    break
        if possible>cap:
            if den>=12*2**14:
                return False,count+1  # retain the prior certified upper bound
            todo.extend((2*den,tuple(2*t+j for t,j in zip(center,signs)))
                        for signs in product((-5,5),repeat=3))
        count+=1
    return True,count



def close_rational_keys(A,B,cos_min):
    # Only acute source pairs that could appear together on the detector.
    # Target shell lengths must have the same square-free part as the sources.
    shells=defaultdict(list)
    for k in B:
        shells[dot(k,k)].append(k)
    @lru_cache(None)
    def compatible(n):
        result=[]
        for m,points in shells.items():
            if isqrt(n*m)**2==n*m:
                ratio=F(n,m)
                result.append((points,isqrt(ratio.numerator),isqrt(ratio.denominator)))
        return result
    keys=set()
    plane_cap=0
    for h in A:
        if not sorted_octant(h):
            continue
        n=dot(h,h)
        planes=defaultdict(list)
        for v in A:
            if h==v:
                continue
            z=dot(v,v)
            hv=dot(h,v)
            if hv**2*cos_min.denominator**2<n*z*cos_min.numerator**2:
                continue
            if hv<0:
                v=neg(v)
                hv=-hv
            u=cross(h,v)
            normal=primitive(u)
            planes[max(normal,neg(normal))].append(v)
            E,Fv=cross(v,u),cross(u,h)
            for targets,a,b in compatible(n):
                for k in targets:
                    if not sorted_octant(k):
                        continue
                    for others,c,d in compatible(z):
                        num=hv*b*d
                        if num%(a*c):
                            continue
                        for l in others:
                            kl=dot(k,l)
                            if abs(kl)!=num//(a*c):
                                continue
                            for L in ((l,neg(l)) if not kl else ((l,) if kl>0 else (neg(l),))):
                                w=cross(k,L)
                                for sign in (-1,1):
                                    rows=tuple(tuple(sign*(a*d*k[i]*E[j]+b*c*L[i]*Fv[j])
                                               +a*c*w[i]*u[j] for j in range(3)) for i in range(3))
                                    keys.add(matrix_key(rows))
        plane_cap=max(plane_cap,1+max((clique_cap(v,cos_min) for v in planes.values()),default=0))
    return keys,plane_cap


def nontwin_cap(A,M,keys,plane_cap,cos_min):
    cap=plane_cap+1
    for key in keys:
        for q in (key,(-key[0],*key[1:])):
            R,s=matrix(q)
            if s in (1,3):
                continue
            possible=[h for h in A if height(primitive(tuple(dot(row,h) for row in R)),'F')<=M]
            if len(possible)>cap:
                cap=max(cap,clique_cap(possible,cos_min))
    return min(cap,len(A))


def band_boxes(points,side,D,a,lo,hi,initial,relatives):
    # Work in fundamental domain for candidate; all four twin cosets needed.
    best=initial
    winner=None
    count=0
    rem=0
    ratio=side/(2*D)
    w,H=ratio.numerator,ratio.denominator
    C=F(12398,1000)
    for rel in relatives:
        R,_=matrix(rel)
        lines=[]
        for v in points:
            k=primitive(tuple(dot(row,v) for row in R))
            N=height(k,'F')
            edge=1-C*C*N/(2*a*a*hi*hi)
            lines.append((*v,dot(v,v),edge.numerator,edge.denominator))
        todo=[(12,0,0,0,lines)]
        while todo:
            den,x,y,z,rows=todo.pop()
            G,s=matrix((den,x,y,z))
            (A,B,C1),(E,F1,G1),(K,L,M)=G
            keep=[]
            attained=0
            for h,k,l,n,top,bot in rows:
                X,Y,Z=A*h+B*k+C1*l,E*h+F1*k+G1*l,K*h+L*k+M*l
                d=s*s*n
                X,Y,Z=d-2*X*X,-2*X*Y,-2*X*Z
                err=35*d
                gap=H*max(abs(X),abs(Y))-w*Z
                if Z*den < -err or gap*den > (H+w)*err or (X*bot-d*top)*den>err*bot:
                    continue
                keep.append((h,k,l,n,top,bot))
                if Z>0 and gap<=0 and X*bot<=d*top:
                    attained+=1
            if attained>best:
                hits=physical_hits(points,(den,x,y,z),rel,side,D,a,lo,hi)
                if len(hits)>best:
                    best=len(hits)
                    winner=((den,x,y,z),rel)
            if len(keep)>best:
                if den>=12*2**11:
                    rem=max(rem,len(keep))
                    continue
                todo.extend((den*2,2*x+i,2*y+j,2*z+k,keep)
                            for i,j,k in product((-5,5),repeat=3))
            count+=1
    return best,winner,count,rem


def physical(args):
    side,D,lo,hi,eps=args.side,args.distance,args.emin,args.emax,args.eps
    if not (side>0 and D>0 and 0<lo<=hi and eps>=0 and args.cutoff>=1):
        raise ValueError('positive geometry, cutoff and ordered energy band required')
    points=[h for h in directions(args.cutoff) if height(h,'F')<=args.cutoff]
    sin_hi,cos_lo=aperture(side,D)
    cap=clique_cap(points,max(F(0),cos_lo-2*eps))
    if min(args.lattice)<=0:
        raise ValueError("positive lattice parameter required")
    def envelope(a):
        return int((2*a*hi/F(12398,1000))**2*(1+sin_hi)/2)
    if args.sharp and eps==0:
        largest=envelope(max(args.lattice))
        B=[h for h in directions(largest) if height(h,"F")<=largest]
        keys,plane=close_rational_keys(points,B,max(F(0),cos_lo))
    identity=(1,0,0,0)
    correct_pose=(24576,7235,4685,-8625)
    twins=[(0,1,i,j) for i,j in product((-1,1),repeat=2)]
    box_caps={}
    for a in args.lattice:
        M=envelope(a)
        library=sum(height(h,'F')<=M for h in directions(M))
        poses=[((-13,13,-4,-4),(2,0,0,1)),((21,1,-20,23),(0,1,1,1)),
               ((19,0,-22,2),(0,1,1,1)),((5,20,-14,21),(0,1,1,1))]
        attained=max(len(physical_hits(points,q,R,side,D,a,lo,hi)) for q,R in poses)
        correct=len(physical_hits(points,correct_pose,identity,side,D,a,lo,hi))
        upper=cap
        if args.sharp and eps==0:
            other=nontwin_cap(points,M,keys,plane,max(F(0),cos_lo))
            twin_seed=max(len(physical_hits(points,q,R,side,D,a,lo,hi)) for q,R in poses if matrix(R)[1]==3)
            t,_,_,residual=band_boxes(points,side,D,a,lo,hi,twin_seed,twins)
            attained=max(attained,t)
            upper=min(cap,max(t,residual,other))
            print("non-twin upper",other)
        if eps>0:
            attained=max(attained,correct)  # a sufficiently small non-cubic perturbation
        if args.boxes:
            if attained not in box_caps:
                box_caps[attained]=rotation_boxes(points,side,D,eps,attained)
            certified,boxes=box_caps[attained]
            if certified:
                upper=attained
            print("orientation boxes checked:",boxes,"tight bound proved:",certified)
        assert attained<=upper
        passing=f'{upper+1+args.spurious}/{len(points)}' if points else 'unattainable (empty list)'

        print(f'a={a} envelope={M} full_list={library} candidate={len(points)} '
              f'wrong=[{attained},{upper}] sufficient={passing} correct_witness={correct}')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--physical',action='store_true')
    parser.add_argument("--sharp",action="store_true")
    parser.add_argument('--boxes',action='store_true')
    parser.add_argument("--cell",nargs=3,metavar=("KIND","M","M_PRIME"),
                        help="compute one exact spherical B and U; KIND is P, I or F")
    parser.add_argument("--spurious",type=int,default=0,help="extra-line budget for reported passing counts")
    parser.add_argument('--cutoff',type=int,default=11)
    for name,default in [('side','410'),('distance','510'),('emin','7'),('emax','30'),('eps','0')]:
        parser.add_argument('--'+name,type=F,default=F(default))
    parser.add_argument('--lattice',type=F,nargs='+',default=list(map(F,['3.52','3.61','4.05','5.43'])))
    args=parser.parse_args()
    start=monotonic()
    if args.spurious<0:
        parser.error("the spurious-spot allowance must be nonnegative")
    if args.cell and args.physical:
        parser.error("choose --physical or --cell")
    if args.physical:
        physical(args)
    elif args.cell:
        kind,m,M=args.cell
        m,M=int(m),int(M)
        if kind not in ("P","I","F") or not 1<=m<=M or args.spurious<0:
            parser.error("require P, I or F, 1 <= M <= M_PRIME and nonnegative spurious count")
        cell=(kind,m,M)
        n,b,u=finite({cell})[cell]
        print(f"list={n} B={b} U={u} accept={b+args.spurious+1} cubic_or_twin={u+args.spurious+1}")
    else:
        for x in (F(1),F(15,2),F(8),F(27)):
            assert limit(3,x)==min(1,F(4,13)+x/39)
            for s in range(3,150,2):
                assert limit(s,x)<=limit(3,x)
        for x in (F(1),F(27),F(60),F(125)):
            for s in range(5,150,2):
                assert limit(s,x)<=limit(5,x)==min(1,F(6,31)+x/155)
        assert limit(15,1)==F(7,93)
        rows=finite(grid())
        tables=table_markdown(rows)
        assert tables in Path(__file__).with_name("NOTES.md").read_text()
        for m in (3,6,8):
            for kind in "PIF":
                A=[h for h in directions(m) if height(h,kind)<=m]
                B=[h for h in directions(2*m) if height(h,kind)<=2*m]
                assert fallback(A,B,0)==rows[kind,m,2*m][2]
        print("Verified",len(rows),"distinct cutoff/list cells and all printed spherical tables.")
    print('seconds:',round(monotonic()-start,2))
