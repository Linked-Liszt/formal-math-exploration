"""Lift tests for the branch where both 52-site members have plane height eight."""
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'fuglede-three-dim'))
from profiles import compatible_rows, masks, values
from census import translate_key, stabilizer
from lifts import shapes

GRID=list(product(range(13),repeat=2))
AP={tuple(sorted((a+b*i)%13 for i in range(4)))
    for a,b in product(range(13),range(1,13))}

def sections(g,s):
    return [(t,tuple(x for x in range(13) if g[13*t+x if s==13 else 13*x+(s*x+t)%13]))
            for t in range(13)]

def charts():
    result=[]
    for mask in masks(13,8):
        bad=[s for s in range(13) if s not in mask]
        pending=set()
        for cs in compatible_rows(mask,8,4):
            g=bytes((sum(values(c)[(y-s*x)%13] for c,s in zip(cs,bad))-20)//13 for x,y in GRID)
            assert sum(g)==52 and max(g)==1
            assert all(sum(xs in AP for _,xs in sections(g,s))<=6 for s in mask)
            pending.add(translate_key(g))
        matrices=list(stabilizer(mask))
        while pending:
            g=min(pending)
            orbit={translate_key(bytes(g[((a*x+b*y)%13)*13+(c*x+d*y)%13] for x,y in GRID))
                   for a,b,c,d in matrices}
            assert orbit<=pending
            pending-=orbit
            for s in range(14):
                rows=sections(g,s)
                if max(len(xs) for _,xs in rows)!=8:
                    continue
                pts=[(x,t) for t,xs in rows for x in xs]
                allowed=tuple(r for r in range(13) if len({(x+r*t)%13 for x,t in pts})==13
                              and max(Counter((x+r*t)%13 for x,t in pts).values())==4)
                result.append((rows,allowed))
    return result

@cache
def anchored(xs,R):
    return shapes(xs,R)

def select(rows,R):
    pools=[(s,xs,anchored(xs,R)) for s,xs in rows if len(xs)>=5]
    pools.sort(key=lambda r:(len(r[2]),-len(r[1])))
    return pools[:4]

def directions(base):
    out=set()
    for (x,h),(y,k) in combinations(base,2):
        out.add((h-k)*pow(x-y,-1,13)%13)
    return out

LINES=[sum(1<<(13*x+(s*x+t)%13) for x in range(13)) for s,t in GRID]
LINES.extend(8191<<(13*t) for t in range(13))

def feasible(pools,K=8):
    def visit(i,previous,affine,infinity):
        if i==len(pools):
            return True
        s,xs,configs=pools[i]
        for h in configs:
            pts=tuple(zip(xs,h))
            d=infinity|directions(pts)
            for c in ([0] if i<2 else range(13)):
                bits=affine
                for s0,earlier in previous:
                    inv=pow(s0-s,-1,13)
                    for index in {13*((x-y)*inv%13)+(z-w-c)*inv%13
                                  for x,z in earlier for y,w in pts}:
                        bits|=1<<index
                if len(d)<=K and all((bits&line).bit_count()+(j//13 in d)<=K
                                      for j,line in enumerate(LINES)):
                    placed=tuple((x,(z+c)%13) for x,z in pts)
                    if visit(i+1,previous+[(s,placed)],bits,d):
                        return True
        return False
    return visit(0,[],0,set())

if __name__=='__main__':
    fours=[set(v) for v in combinations(range(13),4)]
    for A in fours:
        if tuple(sorted(A)) in AP:continue
        for B in fours:
            assert len({(a-b)%13 for a in A for b in B})>7
    cs=charts()
    masks_=sorted({r for _,r in cs})
    assert len(cs)==15 and len(masks_)==10
    for i,(rows,_) in enumerate(cs):
        assert not any(feasible(select(rows,r)) for r in masks_)
        print('marked chart',i,'ten masks refuted',flush=True)
