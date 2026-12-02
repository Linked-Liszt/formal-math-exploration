from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, factorial, prod
from pathlib import Path
from hashlib import sha256
import re
import sys

s=Path(sys.argv[1])
base=s.parent
def hist(w,k):
    """Independent run factorization: multiply each power (1+X_b)^r at once."""
    from itertools import groupby
    d={'':1}
    for b,g in groupby(w):
        r=len(list(g))
        old=d.copy()
        for t,v in old.items():
            for j in range(1,min(k-len(t),r)+1):
                u=t+b*j
                d[u]=d.get(u,0)+v*comb(r,j)
    return d

def tv(x,y):
    a,b=hist(x,len(x)),hist(y,len(y))
    return Fraction(sum(abs(a.get(k,0)-b.get(k,0)) for k in a.keys()|b.keys()),2**(len(x)+1))

for n in range(1,16):
    def winners(paths):
        rows=[tuple(map(int,l.split())) for p in paths for l in p.read_text().splitlines()]
        best=min(d for _,_,d in rows)
        ans=sorted((x,y) for x,y,d in rows if d==best)
        assert len(ans)==len(set(ans))
        return Fraction(best,2**(n+1)),ans
    d,pairs=winners(s/'trace-blocks'/f'{n}-{i}' for i in range(0,1<<n,256))
    for source in ['trace','trace_cross']:
        if (base/source).exists():
            assert (d,pairs)==winners(base/source/str(n)/f'{i}.ok' for i in range(0,1<<n,32))
    toword=lambda x:format(x,f'0{n}b')
    orbits=set()
    for x,y in pairs:
        assert tv(toword(x),toword(y))==d
        rev=lambda v:int(toword(v)[::-1],2)
        orbit=[tuple(sorted((a^c,b^c))) for a,b in [(x,y),(rev(x),rev(y))] for c in [0,2**n-1]]
        assert set(orbit)<=set(pairs)
        orbits.add(min(orbit))
    print('trace',n,d,len(pairs),[(toword(a),toword(b)) for a,b in sorted(orbits)])
assert tv('00000010000','00001000000')>Fraction(63,512)

for k,last,expected in [(1,2,1),(2,4,1),(3,7,2),(4,12,4),(5,16,2)]:
    for n in range(k,last+1):
        keys=[format(i,f'0{k}b') for i in range(1<<k)]
        freq=Counter()
        for i in range(1<<n):
            h=hist(format(i,f'0{n}b'),k)
            freq[tuple(h.get(p,0) for p in keys)]+=1
        assert sum(comb(v,2) for v in freq.values())==(expected if n==last else 0)
    print('first collision',k,last,expected)
for n,k,count in [(30,6,4),(48,7,6),(67,8,2),(78,9,0)]:
    pairs=[l.split() for l in (s/f'n{n}/pairs').read_text().splitlines()]
    assert len(pairs)==len(set(map(tuple,pairs)))==count
    for x,y in pairs:assert len(x)==len(y)==n and x!=y and hist(x,k)==hist(y,k)
    print('padded',n,k,count)
lines=(s/'n78/signs').read_text().splitlines()
assert len(lines)==len(set(lines))==4081
for line in lines:
    assert len(line)==78 and line[0]=='+' and set(line)<=set('+-.' )
    assert all(sum((int(c=='+')-int(c=='-'))*comb(i,j) for i,c in enumerate(line))==0 for j in range(9))
digest=sha256(('\n'.join(sorted(lines))+'\n').encode()).hexdigest()
assert digest=='7e1afd7afeaa03e4b36d53ea7a0e09de30febb8e893abc6c0d86f5b95cbb0da9'
print('exact core histogram',sorted(Counter(len(x.rstrip('.')) for x in lines).items()),digest)
if (base/'nine78/all.txt').exists():
    assert sorted(lines)==sorted((base/'nine78/all.txt').read_text().splitlines())
if (base/'parity78').exists():
    second=[x for i in range(128) for x in (base/'parity78'/f'match-{i}.ok').read_text().splitlines()[:-1]]
    assert sorted(lines)==sorted(second)

w='1000110101010110001110001101010101100011010101010101010101100011100011010101010110001101010101011000111000110'
assert len(w)==109 and w!=w[::-1] and hist(w,9)==hist(w[::-1],9)
bad=list(w)
for i in (3,105):bad[i]=str(1-int(bad[i]))
bad=''.join(bad)
assert [int(a)-int(b) for a,b in zip(w,w[::-1])]==[int(a)-int(b) for a,b in zip(bad,bad[::-1])]
assert hist(bad,9)!=hist(bad[::-1],9)

# Direct ternary search, then direct word-pair search, independent of all lattice filters and the common-bit equations.
k,n=3,12
exact={''.join('+' if a==1 else '-' if a==-1 else '.' for a in (1,*ds)) for ds in product(range(-1,2),repeat=n-1)
       if all(sum(a*comb(i,j) for i,a in enumerate((1,*ds)))==0 for j in range(k))}
assert sorted(exact)==sorted((s/'n12/signs').read_text().splitlines())
pairs=set()
for m in range(k,n+1):
    bins=defaultdict(list)
    for i in range(1<<m):
        w=format(i,f'0{m}b')
        h=tuple(sorted(hist(w,k).items()))
        for u in bins[h]:
            if w[0]!=u[0] and w[-1]!=u[-1]:pairs.add((w,u))
        bins[h].append(w)
assert sorted(pairs)==sorted(tuple(l.split()) for l in (s/'n12/pairs').read_text().splitlines())
print('direct ternary and binary controls',len(exact),len(pairs))

# Billey, Konvalinka and Matsen Thm 1, independently evaluated, including the ten printed terms.
def partitions(total,cap):
    if total==0:yield ()
    p=1
    while p<=min(total,cap):
        for tail in partitions(total-p,p):yield (p,)+tail
        p*=2
def bkm(n):
    def term(p):
        centralizer=prod(a**c*factorial(c) for a,c in Counter(p).items())
        return Fraction(prod((2*sum(p[i:])-1)**2 for i in range(1,len(p))),centralizer)
    return sum(map(term,partitions(n,n)))
assert list(map(bkm,range(1,11)))==[1,1,2,13,114,1509,25595,535753,13305590,382728552]
assert bkm(42)==33889136420378480492869677415186948305278176263020722832251621520063757

if (s/'journal.html').exists():
    from html import unescape
    rows={}
    for tr in re.findall(r'<tr\b[^>]*>(.*?)</tr>',(s/'journal.html').read_text(),re.S|re.I):
        cells=[unescape(re.sub('<.*?>','',x)).strip() for x in re.findall(r'<td\b[^>]*>(.*?)</td>',tr,re.S|re.I)]
        if len(cells)==5 and cells[0].isdigit():
            rows[int(cells[0])]=list(map(int,[c for c in cells[1:] if c.isdigit()]))
    assert set(rows)==set(range(3,31))
    for n,row in rows.items():
        assert list(map(int,(s/f'distinct-{n}').read_text().split()))==[n,*row]
    print('journal Table 1, cells matched',sum(map(len,rows.values())))
