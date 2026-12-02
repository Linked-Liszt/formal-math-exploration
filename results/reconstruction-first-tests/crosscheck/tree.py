"""Evaluate every actual leaf mask, looking up unordered joins by integer IDs."""
from collections import Counter
from array import array
from math import comb

ids={(0,0):0}
def join(a,b):
    if not a or not b: return a or b
    p=tuple(sorted((a,b)))
    return ids.setdefault(p,len(ids)+1)

groups={1:[1]}
restr={1:array('H',[0,1])}
for n in range(1,14):
    if n>1:
        groups[n]=[]
        for i in range(1,n//2+1):
            for a in groups[i]:
                for b in groups[n-i]:
                    if i==n-i and a>b: continue
                    v=join(a,b)
                    groups[n].append(v)
                    restr[v]=array('H',(join(x,y) for y in restr[b] for x in restr[a]))
    sig=[set() for _ in range(n+1)]
    sets=[set() for _ in range(n+1)]
    for v in groups[n]:
        cards=[Counter() for _ in range(n+1)]
        for mask,c in enumerate(restr[v]):cards[mask.bit_count()][c]+=1
        for k,h in enumerate(cards):
            assert sum(h.values())==comb(n,k)
            sig[k].add(tuple(sorted(h.items())))
            sets[k].add(tuple(sorted(h)))
    count=len(groups[n])
    print(n,count,min(k for k in range(1,n+1) if len(sets[k])==count),
          min(k for k in range(1,n+1) if len(sig[k])==count))
    if n in (5,6,7):
        small=4 if n==7 else n-1
        vecs={tuple(dict(h).get(t,0) for t in groups[small]) for h in sig[small]}
        print('card vectors',small,sorted(vecs))
