"""Exact tie counts for the binary rooted quartet index in the range of Coronado's Fig. 3.1."""
from collections import Counter
from math import comb

values={1:Counter({0:1})}
for n in range(2,21):
    cnt=Counter()
    for a in range(1,n//2+1):
        b=n-a
        bonus=comb(a,2)*comb(b,2)
        for p,s in values[a].items():
            for q,t in values[b].items():
                if a==b and p>q:continue
                copies=comb(s+1,2) if a==b and p==q else s*t
                cnt[p+q+bonus]+=copies
    values[n]=cnt
    pairs=sum(comb(s,2) for s in cnt.values())
    print(n,sum(cnt.values()),pairs)
    if n==7:assert pairs==0 and len(cnt)==11
