"""Interpret *each* archived PROFILE input clause as a necessary condition.
Recover the literal dictionary from independent interpolation domains, using
only the documented sample/variable ordering of the submitted encoding.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
import numpy as np
from geometry import D, SUB
from profiles import catalogue, inverse


def audit(p,h,bits,name):
    slopes=[s for s in range(p) if not bits>>s&1]
    L=len(slopes)
    d=L-2
    assert bits>>p==1
    # Sort by first d+1 samples, the public numbering convention.
    rows=sorted(catalogue(p,d,h),key=lambda r:r[1][:d+1])
    center=[r for r in rows if r[0][max(i for i,c in enumerate(r[0]) if c)-1]==0]
    tokens=[None]
    ids={}
    def token(key):
        if key not in ids:
            ids[key]=len(tokens)
            tokens.append(key)
        return ids[key]
    row_domains=[]
    branches=defaultdict(set)
    evaluation={}
    for i in range(L):
        choices=set()
        for c,v in (center if i<2 else rows):
            choices.add(token(('row',i,c)))
            evaluation[c]=v
            for j,a in enumerate(c):
                token(('c',i,j,a))
                branches[i,j,c[j+1:]].add(a)
        row_domains.append(choices)
        for j in range(d+1):
            for a in range(p):
                token(('c',i,j,a))

    @cache
    def multipliers(j,free,k):
        piv=[i for i in range(L) if i not in free]
        matrix=np.array([[pow(s,t,p) for s in slopes] for t in range(j+1)])
        return tuple((-inverse(matrix[:,piv],p) @ matrix[:,free])[piv.index(k)] % p)

    counts=Counter()
    with (SUB/(name+'.cnf')).open() as f:
        for line in f:
            if line.startswith('p '):
                continue
            lits=list(map(int,line.split()))
            assert lits.pop()==0
            pos=[tokens[i] for i in lits if i>0]
            neg=[tokens[-i] for i in lits if i<0]
            if not lits:
                assert any(not g for g in row_domains)
                typ='empty domain'
            elif pos and pos[0][0]=='row':
                assert not neg and set(lits)==row_domains[pos[0][1]]
                typ='row selection'
            elif neg and neg[0][0]=='row':
                if pos:
                    (_,i,c),=neg
                    (_,k,j,a),=pos
                    assert i==k and c[j]==a
                    typ='row value'
                else:
                    cols={i:evaluation[c] for _,i,c in neg}
                    assert len(cols)==L
                    assert any(sum(cols[i][(y-s*x)%p] for i,s in enumerate(slopes))
                               -2*(L-1) not in (0,p,2*p) for x,y in product(range(p),repeat=2))
                    typ='impossible multiplicity'
            elif not pos and len(neg)==2 and neg[0][1:3]==neg[1][1:3]:
                assert neg[0][3]!=neg[1][3]
                typ='exclusive'
            elif not pos:
                assert sorted((i,j) for _,i,j,a in neg)==[(i,0) for i in range(L)]
                assert (sum(a for _,i,j,a in neg)-2*(L-1))%p
                typ='constant moment'
            elif len({e[1] for e in neg+pos})==1:
                _,i,j,_=pos[0]
                assert all(e[2]==j for e in pos)
                suffix=sorted((b,u) for _,k,b,u in neg)
                assert [b for b,u in suffix]==list(range(j+1,d+1))
                assert branches[i,j,tuple(u for b,u in suffix)]<={e[3] for e in pos}
                typ='domain'
            else:
                (_,k,j,x),=pos
                assert all(e[2]==j for e in neg)
                free=tuple(e[1] for e in neg)
                assert j>0 and len(set(free))==len(free)==L-j-1 and k not in free
                assert (sum(m*e[3] for m,e in zip(multipliers(j,free,k),neg))-x)%p==0
                typ='moment'
            counts[typ]+=1
    print(name,sum(counts.values()),flush=True)
    return counts


if __name__=='__main__':
    for p in (11,13):
        counts=Counter()
        for entry in (D/'certificates'/f'manifest-{p}.txt').read_text().splitlines():
            name=entry.split()[0]
            _,kind,h,bits=name.split('-')
            if kind=='profile':
                counts.update(audit(p,int(h),int(bits),name))
        print('total',p,counts,flush=True)
