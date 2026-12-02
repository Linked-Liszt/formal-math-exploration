"""Recover a common symmetric padding from a prescribed signed difference.
A modular contradiction rules out rational and real completions as in PROOF.md.
"""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, factorial, gcd
from functools import reduce
from collections import Counter

def mixed(n,s,K,r):
    return sum((-1)**(i+j)*i**(K-1)*j**(r-1)*comb(n,s-i-j)
               for i in range(1,s) for j in range(1,s-i+1))

def cube(widths):
    coeff=[1]
    for w in widths:
        new=coeff+[0]*w
        for j,h in enumerate(coeff):new[j+w]-=h
        coeff=new
    a,b=[],[]
    for i,h in enumerate(coeff):
        (a if h>0 else b).extend([2*i-sum(widths)]*abs(h))
    return a,b

def completion(n,s,K,a,b,prime=1009):
    assert len(a)==len(b) and Counter(a)==Counter(-x for x in a) and Counter(b)==Counter(-x for x in b)
    m=n-len(a)
    if m<0:return False
    half=m//2
    length=half+1+K//2
    ident=[1]+[0]*s
    def red(x):return x%prime if prime else x
    def inverse(x):return pow(x,-1,prime) if prime else Fraction(1,x)
    def tmul(a,b):return [red(sum(a[i]*b[k-i] for i in range(k+1))) for k in range(s+1)]
    # Scalar [t^s](1+t)^n times the polynomial.
    def observed(poly):return red(sum(comb(n,s-i)*z for i,z in enumerate(poly)))
    fs=[[0]+[red((-1)**(i-1)*i**(2*r-1)) for i in range(1,s+1)] for r in range(1,length+1)]
    f=[None]+fs
    def term(r,values):
        p=red(sum(x**(2*r) for x in values)*inverse(factorial(2*r)))
        return [red(p*x) for x in f[r]]
    def exp_next(q,logs,series):
        out=[0]*(s+1)
        for j in range(1,min(q,len(logs)-1)+1):
            z=tmul(logs[j],series[q-j])
            for i in range(s+1):out[i]+=j*z[i]
        inv=inverse(q)
        return [red(z*inv) for z in out]
    def series(values):
        h=[ident];logs=[None]
        for q in range(1,length+1):
            logs.append(term(q,values))
            h.append(exp_next(q,logs,h))
        return h
    aexp,bexp=series(a),series(b)
    G=[[red(i-j) for i,j in zip(x,y)] for x,y in zip(aexp,bexp)]
    low=K//2
    assert not any(any(p) for p in G[:low])
    h=[ident];logs=[None];powers=[];elementary=[1]
    for r in range(1,half+2):
        # Set the unknown logarithmic coefficient to zero provisionally.
        h.append(exp_next(r,logs,h))
        obs=red(sum(observed(tmul(G[low+r-i],h[i])) for i in range(r+1)))
        pivot=observed(tmul(G[low],f[r]))
        if not pivot:return None
        pr=red(-obs*inverse(pivot)) # p_{2r}(C)/(2r)!
        logs.append([red(pr*x) for x in f[r]])
        h[r]=[red(x+y) for x,y in zip(h[r],logs[-1])]
        powers.append(red(pr*factorial(2*r)*inverse(2)))
        elementary.append(red(sum((-1)**(i-1)*powers[i-1]*elementary[r-i]
                                  for i in range(1,r+1))*inverse(r)))
    if elementary[-1]:return False
    return elementary[:-1]

def sweep(n,s,K,extent):
    counts=Counter()
    for widths in combinations_with_replacement(range(1,extent+1),K):
        if reduce(gcd,widths)>1:continue
        a,b=cube(widths)
        if n==32 and len(a)==32:
            counts['variance']+=1
            continue
        result=completion(n,s,K,a,b)
        if result is None:result=completion(n,s,K,a,b,1013)
        if result is not False:result=completion(n,s,K,a,b,0)
        if result is False:counts['moment']+=1
        else:
            counts['undecided']+=1
            print('candidate',n,widths,result,flush=True)
    print(n,extent,sorted(counts.items()),flush=True)

if __name__=='__main__':
    for n,s,k in [(27,6,4),(32,10,6),(12,4,6)]:
        assert all(mixed(n,s,k,r) for r in range(1,n+1))
    aa=[1,1,4,6,7,8,8,9,10,12,15,15];bb=[0,3,4,5,6,7,9,10,11,12,13,16]
    common=Counter(aa)&Counter(bb)
    a=[i-8 for i in (Counter(aa)-common).elements()]
    b=[i-8 for i in (Counter(bb)-common).elements()]
    recovered=completion(12,4,6,a,b,0)
    print('positive control, elementary symmetric functions of squared padding radii',recovered,flush=True)
    assert recovered == [1,21,84,64]
    assert completion(32,10,6,a,b,0) is False
    import sys
    if len(sys.argv)>1:
        n=int(sys.argv[1]);s,k=(6,4) if n==27 else (10,6)
        sweep(n,s,k,int(sys.argv[2]))
