"""Independent incidence, pair and height checks. Run with Python -B."""
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

P = 13
field = range(P)
grid = list(product(field, repeat=2))
normals = [(1,x,y) for x,y in grid] + [(0,1,x) for x in field] + [(0,0,1)]
result = Path(__file__).resolve().parents[1]
scratch = result.parents[1] / '.scratch/referee-fuglede-three-dim'

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def pair(p,E,B):
    if not E or len(E)!=len(B):
        return False
    columns = [[dot(x,y)%p for x in E] for y in B]
    for a,b in combinations(columns,2):
        counts = Counter((u-v)%p for u,v in zip(a,b))
        if any(counts[i]*p!=len(E) for i in range(p)):
            return False
    return True

def normal(v):
    scale = pow(next(t for t in v if t%13),-1,13)
    return tuple(t*scale%13 for t in v)

def delta(a,b):
    return tuple((x-y)%13 for x,y in zip(a,b))

def intercept(s,pt,p=13):
    x,y=pt
    return x if s==p else (y-s*x)%p

def profiles(points,p):
    return [Counter(intercept(s,v,p) for v in points) for s in range(p+1)]

def explicit_grid():
    profiles_ = []
    for c,b,a in [(7,0,11),(5,12,10),(3,5,6),(3,4,7),(7,7,3),(3,11,2)]:
        profiles_.append([(c+b*t*t+a*t**4)%13 for t in field])
    q = set()
    for x,y in grid:
        value = sum(v[(y-s*x)%13] for s,v in enumerate(profiles_,7))
        assert value in (15,28)
        if value==28:
            q.add((x,y))
    actual = profiles(q,13)
    assert [list(c[t] for t in field) for c in actual[7:13]]==profiles_
    assert [s for s,c in enumerate(actual) if max(c.values())>=8]==[10]
    assert sorted(actual[10].values())[-2:]==[8,8]
    return q

def row_data():
    q=explicit_grid()
    chart={((x-10)*7%13,((y-10)-10*(x-10))*7%13) for x,y in q}
    allowed={r for r in field if len({(x+r*y)%13 for x,y in chart})==13
             and max(Counter((x+r*y)%13 for x,y in chart).values())==3}
    rows=[(s,sorted(x for x,y in chart if y==s)) for s in (11,1,10)]
    assert allowed=={0,2,3,4,5,8,10,11}
    assert [v for s,v in rows]==[[0,1,2,4,5,6,7,12],[1,2,3,4,9,10,11,12],[0,1,6,8,11,12]]
    return rows,allowed

lines = [sum(1<<i for i,d in enumerate(normals) if dot(d,n)%13==0) for n in normals]
@cache
def bit(a,b):
    return 1<<normals.index(normal(delta(a,b)))

def height_check():
    rows,allowed=row_data()
    active=[([],0)]
    for index,(s,xs) in enumerate(rows):
        # Branch on each slope from the fixed anchor, so every height is tried exactly once.
        start=xs[0]
        shapes=[[(start,s,0)]]
        for x in xs[1:]:
            new=[]
            for shape in shapes:
                for r in allowed:
                    h=(x-start)*r%13
                    slopes=Counter((h-z)*pow(x-u,-1,13)%13 for u,_,z in shape)
                    if slopes.keys()<=allowed and max(slopes.values())<=2:
                        new.append(shape+[(x,s,h)])
            shapes=new
        survivors=[]
        margins=Counter()
        for base,dirs in active:
            for row in shapes:
                for offset in (field if index==2 else [0]):
                    layer=[(x,s,(z+offset)%13) for x,s,z in row]
                    mask=dirs
                    for a,b in combinations(layer,2):
                        mask|=bit(a,b)
                    for a,b in product(base,layer):
                        mask|=bit(a,b)
                    worst=max((mask&line).bit_count() for line in lines)
                    margins[worst]+=1
                    if worst<=8:
                        survivors.append((base+layer,mask))
        print(s,len(shapes),len(survivors),sorted(margins.items()))
        assert (len(shapes),len(survivors))==[(3,3),(3,3),(68,0)][index]
        active=survivors

def check_incidence():
    rng=Random(902)
    for N in [0,1,8,14,119,120,160,182,183]+[rng.randrange(184) for _ in range(50)]:
        bits=sum(1<<i for i in rng.sample(range(183),N))
        ns=[(bits&line).bit_count() for line in lines]
        assert sum(ns)==14*N and sum(n*n for n in ns)==N*N+13*N
        assert sum((n-8)*(n-10) for n in ns)==N*N-239*N+14640>150
    assert min(N*N-239*N+14640 for N in range(184))==360
    for m in (8,9):
        for k in range(6,15):
            assert all(a<=3 for a in range(14) if 13*(a+m)<=k*m+(14-k)*13)
        assert not any(13*(m+a)==t*m+(14-t)*13 for a in range(2,14-m) for t in range(15))
        E=rng.sample(list(product(field,repeat=3)),13*m)
        for line in rng.sample(normals,12):
            q=rng.choice(E)
            a=sum(all(not v for v in delta(x,q)) or normal(delta(x,q))==line for x in E)
            occupancies=[sum(dot(n,delta(x,q))%13==0 for x in E) for n in normals if dot(n,line)%13==0]
            assert sum(occupancies)==13*(m+a)
    for a,b in grid:
        v=[(a*t+b)%13 for t in field]
        assert all(sum(n*t**j for t,n in enumerate(v))%13==0 for j in range(11))
        if a:
            assert sum(v)==78 and sum(v)+13==91
    for d,m in [(3,3),(2,4)]:
        hits=set()
        for j in range(1,d+1):
            for c in product(field,repeat=j+1):
                if c[-1]==0 or c[-2]!=0: continue
                v=[sum(b*t**k for k,b in enumerate(c))%13 for t in field]
                if sum(v)<=13*m<=sum(v)+13*v.count(0) and sum(v)%13==0:
                    hits.add(c)
        expected=({(3,0,0,k) for k in [2,3,10,11]}|{(9,0,0,k) for k in [4,6,7,9]}
                  if d==3 else {(4 if k in {t*t%13 for t in field} else 8,0,k) for k in range(1,13)})
        assert hits==expected
    G={pow(6,j,31) for j in range(6)}
    pts={(0,0),(0,1)}|{(2*g%31,y) for g in G for y in (2,5,27,30)}|{(4*g%31,y) for g in G for y in (3,9,15,17,23,29)}
    assert len(pts)==62
    cap={(x,pow(x,-1,31)) for x in G}
    fs,cs=profiles(pts,31),profiles(cap,31)
    assert {s for s,c in enumerate(fs) if max(c.values())==2}==G=={s for s,c in enumerate(cs) if max(c.values())==2}
    assert max(max(c.values()) for c in cs)==2 and max(max(c.values()) for c in fs)==6

def check_pairs():
    sys.path.insert(0,str(result/'reference'))
    from spectral import analyze
    def compare(p,d,E,B):
        value=pair(p,E,B)
        actual=analyze(p,d,E,B)
        assert value==actual['spectral']
        if value: assert not actual['failures']
        return value
    rng=Random(39)
    for p,d in [(2,3),(3,2),(5,3),(13,3)]:
        points=list(product(range(p),repeat=d))
        for n in [1,2,p,p+1]:
            for _ in range(8):
                compare(p,d,rng.sample(points,n),rng.sample(points,n))
    for E in combinations(list(product(range(3),repeat=2)),3):
        space=list(product(range(3),repeat=2))
        found=analyze(3,2,E)
        assert found['spectral']==any(pair(3,E,B) for B in combinations(space,3))
        if found['spectral']: assert pair(3,E,found['candidate_spectrum'])
    E=[(t,t*t,7*t**3) for t in field]
    B=[(u,0,0) for u in field]
    assert compare(13,3,E,B)
    E=[(t*t,t,t,3) for t in field]+[(2*t*t,2*t,t,2) for t in field]
    B=[(0,2*u,0,u*u) for u in field]+[(1,0,-4*u,2*u*u) for u in field]
    assert compare(13,4,E,B) and compare(13,4,B,E)
    B[0]=(0,0,0,1)
    assert not compare(13,4,E,B) and not compare(13,4,E,B[:-1])
    try:
        analyze(13,3,[(1,0,0),(14,0,0)])
    except ValueError: pass
    else: raise AssertionError('accepted duplicate')

if __name__=='__main__':
    check_pairs()
    check_incidence()
    height_check()
    print('geometry and pair checks passed')
