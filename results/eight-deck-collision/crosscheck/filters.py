"""Exercise individual reductions on explicit assignments, including false positives."""
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from fractions import Fraction
from math import comb, factorial, prod
from pathlib import Path
import subprocess
import sys
from literals import ROOT, rows, run_deck, words

s=Path(sys.argv[1])
def signature(x,y):
    return "".join("+" if a>b else "-" if a<b else "." for a,b in zip(x,y))

def extensions():
    literal={}
    for n in range(8):
        for w in words(n):
            literal[w]=Counter("".join(w[i] for i in take) for j in range(n+1)
                               for take in combinations(range(n),j))
            for k in range(1,n+1):
                via=Counter()
                for q in words(k):
                    count=literal[w][q]
                    if count:
                        # At k=n the only contributing q is w itself.
                        for p,mult in literal[q].items():
                            via[p]+=count*mult
                expected={p:count*comb(n-len(p),k-len(p))
                          for p,count in literal[w].items() if len(p)<=k}
                assert via==expected

def one_mark():
    for n in range(3,11):
        for k in range(3,min(8,n)+1):
            oracle=set()
            for suffix in product(".+-",repeat=n-1):
                d="+"+"".join(suffix)
                if all(sum(((c=="+")-(c=="-"))*i**j for i,c in enumerate(d))==0
                       for j in range(k)):
                    oracle.add(d)
            p=s/f"oracle-{n}-{k}"
            subprocess.run([s/"ladder",str(n),str(k),p],stdout=subprocess.DEVNULL,check=True)
            actual=[v for f in p.glob("*.ok") for v in f.read_text().splitlines()]
            assert sorted(actual)==sorted(oracle)

def parity_counts():
    for n in range(3,16):
        for k in range(3,min(n,8)+1):
            halves=[]
            for parity in (0,1):
                pos=list(range(parity,n,2))
                vals=[Fraction(i-(parity==0),2) for i in pos]
                weight=[[prod(x-j for j in range(a))*Fraction(1,factorial(a))
                         for a in range(1,k)] for x in vals]
                # Convert the exact Fractions to a common integer denominator.
                den=4**(k-1)
                scaled=[[int(u*den) for u in row] for row in weight]
                count=0
                for signs in product((-1,0,1),repeat=len(pos)):
                    if pos[0]==0 and signs[0]!=1:continue
                    if pos[-1]==n-1 and not signs[-1]:continue
                    if all(sum(d*row[a] for d,row in zip(signs,scaled))%den==0
                           for a in range(k-1)):count+=1
                halves.append(count)
            raw=subprocess.check_output([s/"submitted",str(n),str(k)],text=True)
            done=raw.splitlines()[-1].split()
            assert list(map(int,done[3:5]))==halves

def packing():
    for k in (8,9):
        off=mask=guard=0; shifts=[]; moduli=[]
        for j in range(1,k):
            bits=2*j-j.bit_count();mod=2**bits
            shifts.append(off);moduli.append(mod)
            mask|=(mod-1)<<off;guard|=mod<<off;off+=bits+1
        assert (off<64 if k==8 else off==67)
        def pack(xs):return sum(x<<shift for x,shift in zip(xs,shifts))
        patterns=[[((m-1) if b else 0) for m,b in zip(moduli,choice)]
                  for choice in product((0,1),repeat=k-1)]
        for a in patterns:
            for b in patterns:
                sa,sb=pack(a),pack(b)
                assert (sa+sb)&mask==pack([(x+y)%m for x,y,m in zip(a,b,moduli)])
                assert ((guard|sa)-sb)&mask==pack([(x-y)%m for x,y,m in zip(a,b,moduli)])

def two_marks():
    # Every normalized ordered pair, including those failing one mark.
    for n in range(2,8):
        for x in words(n):
            if x[0]!="1":continue
            for y in words(n):
                if y[0]!="0":continue
                d=[int(a)-int(b) for a,b in zip(x,y)]
                c=[int(a)+int(b)-1 for a,b in zip(x,y)]
                for l,h in ((0,0),(0,1),(1,0),(0,2),(1,1),(2,0)):
                    def cnt(w):
                        ret=0
                        for u in combinations(range(n),l+h+2):
                            ret+=(2*int(w[u[l]])-1)*(2*int(w[u[-1]])-1)
                        return ret
                    linear=sum(comb(i,l)*comb(j-i-1,h)*(d[i]*c[j]+c[i]*d[j])
                               for j in range(n) for i in range(j))
                    assert cnt(x)-cnt(y)==2*linear

def structural():
    def reduce_seam(u,c,v):
        stack=[]
        for sign,b in [(1,a) for a in u]+[(-1,a) for a in c[::-1]]+[(1,a) for a in v]:
            if stack and stack[-1]==(-sign,b):stack.pop()
            else:stack.append((sign,b))
        return "".join(a for _,a in stack) if all(sign==1 for sign,_ in stack) else None
    for n in range(2,6):
        for x,y in combinations(words(n),2):
            for k in (1,2):
                if run_deck(x,k)!=run_deck(y,k):continue
                for j in range(4):
                    for c in words(j):
                        a,b=reduce_seam(x,c,y),reduce_seam(y,c,x)
                        if a is not None and b is not None:assert run_deck(a,k+1)==run_deck(b,k+1)
    for k in range(1,6):
        for shifts in combinations_with_replacement(range(1,7),k):
            a=[1]
            for v in shifts:
                a=[x-y for x,y in zip(a+[0]*v,[0]*v+a)]
            assert a[::-1]==[(-1)**k*x for x in a]
            assert all(sum(x*comb(i,j) for i,x in enumerate(a))==0 for j in range(k))

def symmetry():
    for n in range(3,16):
        for half in product((-1,0,1),repeat=n//2-1):
            sign=(1,)+half
            d=sign+(0,)*(n%2)+tuple(-a for a in reversed(sign))
            for k in (3,5,7,8,9):
                ordinary=all(sum(c*comb(i,j) for i,c in enumerate(d))==0 for j in range(k))
                centered=all(sum(c*(n-1-2*i)**j for i,c in enumerate(sign))==0
                             for j in range(1,k,2))
                assert ordinary==centered
    for n in range(2,10):
        pal=[w for w in words(n) if w==w[::-1]]
        levels={w:run_deck(w,n) for w in pal}
        for x,y in combinations(pal,2):
            left,right=levels[x],levels[y]
            first=min(len(p) for p in left.keys()|right.keys() if left[p]!=right[p])
            assert first%2==1

def adverse():
    # Move the common letters while preserving ALL signed position moments.
    for k in (8,9):
        x,y=rows[k][0]
        i=next(i for i in range(len(x)) if x[i]==y[i])
        indices={i,len(x)-1-i}
        def flip(w):return "".join(str(1-int(c)) if i in indices else c for i,c in enumerate(w))
        a,b=flip(x),flip(y)
        assert signature(x,y)==signature(a,b)
        assert run_deck(a,k)!=run_deck(b,k)
        # Test the proposed verifier as a black box on this rejection.
        sys.path.insert(0,str(ROOT))
        from verify import check_pair
        try: check_pair(a,b,k)
        except ValueError as ex:assert str(ex)=="deck mismatch"
        else:raise AssertionError("accepted a one-mark-preserving mutation")
        print("rejected",k,"orbit",sorted(indices))
    for k in (8,9):
        for x,y in rows[k]:
            # Wildcard with k letters before a marked 1 at the next degree.
            v=sum(comb(i,k)*(int(a)-int(b)) for i,(a,b) in enumerate(zip(x,y)))
            print("next one-mark difference",k,v)
    # At 48 compare directly with prior refereed representatives.
    import re
    reps=re.findall(r"(?m)^[01]{48}$",(ROOT.parent/"seven-deck-collision"/"NOTES.md").read_text())
    expected={(w,w[::-1]) for w in reps}
    assert len(expected)==6
    found={tuple(line.split()) for line in (s/"pairs-48-7").read_text().splitlines()}
    assert expected==found
    submitted=subprocess.check_output([s/"submitted","48","7"],text=True)
    assert expected=={tuple(line.split()[1:]) for line in submitted.splitlines() if line.startswith("PAIR ")}

def consumer_precondition():
    # This intentionally violates the upstream "at least one difference" contract.
    exe=s/"families-control"
    subprocess.run(["g++","-std=c++20","-O3",str(ROOT/"families.cpp"),"-o",str(exe)],check=True)
    output=subprocess.check_output([exe,"8","8","all"],input="........\n",text=True)
    hits=[line.split()[1:] for line in output.splitlines() if line.startswith("PAIR ")]
    print("all-zero external difference, emitted pairs",len(hits),
          "self-pairs",sum(x==y for x,y in hits))

extensions();one_mark();parity_counts();packing();two_marks();structural();symmetry();adverse();consumer_precondition();print("layer checks passed")
