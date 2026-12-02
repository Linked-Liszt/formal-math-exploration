"""Translation quotient by zero centroid, followed by multiplier fixed counts."""
from collections import Counter
from itertools import combinations
import subprocess
import sys
from pathlib import Path

def inventory(p):
    words = {}
    for a,b,c in combinations(range(p),3):
        d = (-a-b-c) % p
        if d<=c: continue
        w=(a,b,c,d)
        delta=Counter(min(y-x,p-y+x) for x,y in combinations(w,2))
        if max(delta.values())<=2:
            assert len(delta)>=4
            words[w]=sum(1<<(j-1) for j in delta)
    return words

def action(w,u,p):
    return tuple(sorted(x*u%p for x in w))

def run(p,work):
    words=inventory(p)
    def order(u):
        t=u; n=1
        while t!=1: t=t*u%p; n+=1
        return n
    gen=next(u for u in range(1,p) if order(u)==p-1)
    fixed=[0,0]
    for d,multiplicity in sorted(Counter(map(order,range(1,p))).items()):
        u=pow(gen,(p-1)//d,p)
        seen=set(); items=Counter()
        for w in words:
            if w in seen: continue
            members=[]
            while w not in seen:
                seen.add(w);members.append(words[w]);w=action(w,u,p)
            mask=0
            for color in members:
                if mask&color: break
                mask|=color
            else:
                if len(members)<=p//8 and mask.bit_count()-4*len(members)<=(p//2)%4:
                    items[mask]+=1
        # At retained excess <4 the cycle length is floor(popcount/4).
        path=work/f'fixed-{p}-{d}'
        if not path.exists():
            data=''.join(f'{m} {w}\n' for m,w in items.items())
            output=subprocess.check_output([work/'packing',str(p//2)],input=data,text=True)
            path.write_text(output)
        counts=list(map(int,path.read_text().split()))
        for i,c in enumerate(counts):fixed[i]+=multiplicity*c
        print(p,d,counts,flush=True)
    assert all(c%(p-1)==0 for c in fixed)
    print('orbits',p,*[c//(p-1) for c in fixed],flush=True)

if __name__=='__main__':
    for p in map(int,sys.argv[2:]):run(p,Path(sys.argv[1]))
