"""Standalone exact witness checks. Python standard library. Run without -O."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product

def points(mask,w):
    return {divmod(i,w) for i in range(mask.bit_length()) if mask>>i&1}

def reduce(p,box):
    return tuple(v%n for v,n in zip(p,box)) if box else p

def differences(A,B,box=None):
    return Counter(reduce((x-u,y-v),box) for x,y in A for u,v in B)

def equivalent(A,B,box=None):
    x,y=next(iter(A))
    return any({reduce((u+s*(i-x),v+s*(j-y)),box) for i,j in A}==B
               for u,v in B for s in (-1,1))

def motifs():
    A,B=points(5,4),points(258,4)
    assert differences(A,B,(4,4))==differences(B,A,(4,4))
    for c in product(range(4),repeat=2):
        def flip(S): return {reduce((c[0]-x,c[1]-y),(4,4)) for x,y in S}
        assert flip(A)!=A or flip(B)!=B
    for w,m,n,box in ((7,4555,6377,None),(5,2555,7154,None),(4,5510,9500,None),(5,107,167,(2,5))):
        A,B=points(m,w),points(n,w)
        assert differences(A,A,box)==differences(B,B,box) and not equivalent(A,B,box)
    A,B=points(191,3),points(251,3)
    assert A=={(i,j) for i,j in product(range(3),repeat=2) if i<=j+1 and i+j<=3}
    assert B=={(i,j) for i,j in product(range(3),repeat=2) if j<=i+1 and i+j<=3}
    a,b=differences(A,A),differences(B,B)
    assert len(A)==len(B)==7 and a.keys()==b.keys() and (a[0,2],b[0,2])==(2,1)

# Pairs a+b sqrt(d). The sign test compares squares only when terms oppose.
def plus(x,y): return x[0]+y[0],x[1]+y[1]
def neg(x): return -x[0],-x[1]
def minus(x,y): return plus(x,neg(y))
def times(x,y,d):return x[0]*y[0]+d*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def over(x,y,d):
    a,b=times(x,(y[0],-y[1]),d)
    norm=y[0]**2-d*y[1]**2
    return Q(a,norm),Q(b,norm)
def sig(x):
    return int(x>0)-int(x<0)
def sign(x,d):
    a,b=x
    if a*b>=0: return sig(a+b)
    return sig(a)*sig(a*a-d*b*b)
def rank(rows,d):
    basis={}
    for row in rows:
        v=list(row)
        for j in sorted(basis):
            if any(v[j]):
                t=v[j]
                v=[minus(x,times(t,y,d)) for x,y in zip(v,basis[j])]
        pivot=next((j for j,x in enumerate(v) if any(x)),None)
        if pivot is not None: basis[pivot]=[over(x,v[pivot],d) for x in v]
    return len(basis)

def clip(poly,u,h,side,d):
    def distance(p):
        return minus(plus(times(p[0],u[0],d),times(p[1],u[1],d)),(h,0))
    cut=[]
    for i,b in enumerate(poly):
        a=poly[i-1]
        va,vb=distance(a),distance(b)
        inside=side*sign(vb,d)>=0
        if inside!=(side*sign(va,d)>=0):
            t=over(va,minus(va,vb),d)
            cut.append(tuple(plus(x,times(t,minus(y,x),d)) for x,y in zip(a,b)))
        if inside: cut.append(b)
    return cut

def ct():
    half=Q(1,2)
    for m,d in ((3,3),(4,2)):
        angles=[((1,0),(0,0))]
        if m==3: angles += [((s*half,0),(0,half)) for s in (1,-1)]
        else: angles += [((0,half),(0,half)),((0,0),(1,0)),((0,-half),(0,half))]
        rows=[]
        for u,b in product(angles,range(-4,5)):
            row=[]
            for x,y in product(range(-2,2),repeat=2):
                if (2*x+1)**2+(2*y+1)**2>16: continue
                poly=[((x+i,0),(y+j,0)) for i,j in ((0,0),(1,0),(1,1),(0,1))]
                poly=clip(poly,u,b-Q(1,4),1,d)
                poly=clip(poly,u,b+Q(3,4),-1,d)
                area=(0,0)
                for i,q in enumerate(poly):
                    p=poly[i-1]
                    area=plus(area,minus(times(p[0],q[1],d),times(p[1],q[0],d)))
                row.append(area)   # twice physical area, common nonzero scale
            rows.append(row)
        assert rank(rows,d)==(12 if m==3 else 11)

def cone():
    def weights(s):
        axis=next(i for i,x in enumerate(s) if abs(x)==4)
        for offsets in product((-1,1),repeat=2):
            it=iter(offsets)
            vel=[-2*x+(0 if i==axis else next(it)) for i,x in enumerate(s)]
            breaks={Q(0),Q(1)}
            for x,v in zip(s,vel):
                if v: breaks.update(Q(t-x,v) for t in (-1,0,1) if 0<Q(t-x,v)<1)
            row=[Q(0)]*8
            cuts=sorted(breaks)
            for a,b in zip(cuts,cuts[1:]):
                p=[x+(a+b)*v/2 for x,v in zip(s,vel)]
                if all(-1<=x<=1 for x in p):
                    idx=sum(2**i*(x>=0) for i,x in enumerate(reversed(p)))
                    row[idx]+=b-a
            yield [(x,0) for x in row]
    def score(sources):
        worst=Q(0)
        for c in product((-1,1),repeat=3):
            for n in product((-1,0,1),repeat=3):
                if not any(n): continue
                angles=[]
                for s in sources:
                    v=[2*x-y for x,y in zip(s,c)]
                    angles.append(Q(sum(x*y for x,y in zip(n,v))**2,sum(x*x for x in n)*sum(x*x for x in v)))
                worst=max(worst,min(angles))
        return worst
    for s,r in ((((4,0,0),(0,4,0)),6),(((0,4,0),(4,3,0)),8)):
        rows=[row for p in s for row in weights(p)]
        assert score(s)==Q(32,51) and rank(rows,2)==r
        assert all(any(any(x) for x in column) for column in zip(*rows))

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O to enable assertions')
    motifs()
    ct()
    cone()
    print('All five exact witness checks passed.')
