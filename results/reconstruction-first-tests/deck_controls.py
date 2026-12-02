"""Under one 6 GiB scope, replay the published six terms and the previous two in-house terms."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import subprocess
import sys

def direct(n,k):
    groups=Counter()
    for w in product('01',repeat=n):
        deck=tuple(sorted(''.join(w[i] for i in idx) for idx in combinations(range(n),k)))
        groups[deck]+=1
    return sum(m*(m-1)//2 for m in groups.values())

s=Path(sys.argv[1])
s.mkdir(parents=True,exist_ok=True)
r=Path('results/eight-deck-collision/crosscheck')
for name in ['ladder','fill']:
    subprocess.run(['g++','-std=c++20','-O3',r/f'{name}.cpp','-o',s/name],check=True)
for k,(n,h) in enumerate([(2,1),(4,1),(7,2),(12,4),(16,2),(30,4),(48,6),(67,2)],1):
    if k<=3:
        assert [direct(m,k) for m in range(k,n+1)]==[0]*(n-k)+[h]
    else:
        work=s/f'signs-{k}'
        subprocess.run([s/'ladder',str(n),str(k),work],check=True)
        size=3**(((n-1)//2+1)//2)
        stride=max(1,(size+80)//81)
        data=''.join((work/f'{i}.ok').read_text() for i in range(0,size,stride))
        result=subprocess.run([s/'fill',str(k)],input=data,capture_output=True,text=True,check=True)
        pairs=[tuple(line.split()) for line in result.stdout.splitlines()]
        assert len(pairs)==len(set(pairs))==h
        assert all(len(x)==len(y)==n and x!=y for x,y in pairs)
    print('least colliding length and number of pairs',k,n,h,flush=True)
