"""Exact witness checks and independent six-site beltway rows (standard library)."""
from collections import Counter,defaultdict
from itertools import combinations
from math import comb
from fractions import Fraction as Q
from itertools import product

LINE={
 6:[[0,1,4,10,12,17],[0,1,8,11,13,17]],
 7:[[0,1,5,7,8,10,12],[0,1,2,5,7,9,12]],
 8:[[0,1,5,6,8,9,11,13],[0,1,2,5,6,8,10,13]],
 9:[[0,1,2,3,4,6,7,8,11],[0,1,4,5,6,7,8,9,11]],
 13:[[0,2,3,5,7,9,10,13,16,17,18,22,28],[0,2,7,9,13,14,15,17,18,19,22,25,28],
     [0,2,6,11,12,13,15,17,18,20,21,25,28],[0,2,3,5,6,9,11,13,15,16,20,21,28]],
 14:[[0,1,3,4,5,8,10,11,13,14,15,20,22,26],[0,1,3,4,7,9,10,11,12,14,16,21,22,26],
     [0,1,5,10,11,12,13,15,17,19,20,22,23,26],[0,1,7,9,11,12,13,16,18,19,21,22,23,26]],
 15:[[0,1,4,5,8,9,10,11,12,13,19,23,25,26,28],[0,1,2,3,10,13,15,16,17,19,20,21,24,25,28],
     [0,1,2,3,4,5,6,10,13,14,18,19,21,25,28],[0,1,7,8,10,11,15,19,20,22,23,24,25,26,28]]
}
def orientations(factors):
    result=set()
    for bits in product((False,True),repeat=len(factors)):
        p=[1]
        for f,flip in zip(factors,bits):
            q=f[::-1] if flip else f
            out=[0]*(len(p)+len(q)-1)
            for i,a in enumerate(p):
                for j,b in enumerate(q):
                    out[i+j]+=a*b
            p=out
        result.add(tuple(p))
    return result

def numeric(s):
    # Independent concrete enumeration. Require every added point's distances
    # in the residual Counter before subtracting; normalize each complete row.
    w=s[-1]
    pending=Counter(difference(s))
    del pending[w]
    found=set()
    def extend(points,unused):
        if not unused:
            xs=tuple(sorted(points))
            found.add(min(xs,tuple(w-x for x in xs[::-1])))
            return
        d=max(unused)
        for t in {w-d,d}:
            new=Counter(abs(t-x) for x in points)
            if all(unused[x]>=k for x,k in new.items()):
                extend(points+[t],unused-new)
    extend([0,w],pending)
    return found

def difference(s):
    return sorted(b-a for a,b in combinations(s,2))

def check_line(n, rows):
    seen=set()
    for s in rows:
        assert len(s)==n and s==sorted(set(s)) and s[0]==0
        assert difference(s)==difference(rows[0])
        key=min(tuple(s),tuple(s[-1]-a for a in reversed(s)))
        assert key not in seen
        seen.add(key)

def circular_row(v,k=6):
    # Positive cyclic gaps, one lexicographically least dihedral word per orbit.
    census=defaultdict(int)
    for cut in combinations(range(1,v),k-1):
        s=(0,)+cut
        gaps=tuple(b-a for a,b in zip(s,s[1:]+(v,)))
        if any(gaps>word[i:]+word[:i] for word in (gaps,gaps[::-1]) for i in range(k)):
            continue
        profile=tuple(sorted(min(b-a,v-b+a) for a,b in combinations(s,2)))
        census[profile]+=1
    return dict(sorted(Counter(census.values()).items()))

def six_moments(a,b,c,u,v):
    p=[6,0,a,u,b,v,c+Q(5,3)*u*u]
    e=[1]
    for k in range(1,7):
        e.append(Q(sum((-1)**(j-1)*e[k-j]*p[j] for j in range(1,k+1)),k))
    for k in range(7,13):
        p.append(sum((-1)**(j-1)*e[j]*p[k-j] for j in range(1,7)))
    return [sum((-1)**j*comb(k,j)*p[j]*p[k-j] for j in range(k+1)) for k in (8,10,12)]

def check_identities():
    # Weighted degrees at most 12; each coordinate grid exceeds its degree.
    for a,b,c in product(range(7),range(4),range(3)):
        baseline=six_moments(a,b,c,0,0)
        for u,v in product(range(5),range(3)):
            U,V,W=u*u,u*v,v*v
            terms=[104*a*U-Q(528,5)*V,
                   (Q(455,3)*a*a+570*b)*U-116*a*V-Q(1248,5)*W,
                   2232*U*U+(Q(220,3)*a**3+994*a*b+2868*c)*U
                   +(407*a*a-Q(2946,5)*b)*V-Q(26988,25)*a*W]
            assert six_moments(a,b,c,u,v)==[x+y for x,y in zip(baseline,terms)]

if __name__=='__main__':
    check_identities()
    for n,rows in LINE.items():check_line(n,rows)
    try: check_line(6,[LINE[6][0],LINE[6][0]])
    except AssertionError:pass
    else:raise ValueError('negative control failed')
    # Non-palindromic cofactor discovered by the factor search.
    fs=[(1,0,-1,0,0,0,1),(1,0,0,-1,0,0,0,0,0,1),
        (1,0,1,1,1,1,1,2,1,1,1,1,0,1)]
    polys=orientations(fs)
    assert len(polys)==8 and all(set(p)<={0,1} for p in polys)
    check_line(13,[[i for i,b in enumerate(p) if b] for p in polys if p<p[::-1]])
    for n,rows in LINE.items():
        assert len(numeric(rows[0]))==len(rows)
    for n,s,k in [(27,6,4),(32,10,6)]:
        assert [i for i in range(1,n+1) if not sum((-1)**(j-1)*j**(i-1)*comb(n,s-j)
                for j in range(1,s+1))]==[k]
    for v in (31,32,33):
        row=circular_row(v)
        if v==32:assert row=={1:13527,2:442,3:3,4:7}
        if v==31:assert row=={1:11978,2:60,5:1}
        if v==33:assert row=={1:16493,2:285}
        print('period',v,'six-point row',row)
    print('Line witnesses, reciprocal switches, Moser pivots and negative control passed.')
