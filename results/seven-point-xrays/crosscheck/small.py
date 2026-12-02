"""All convex subsets, complete forward signatures, and distinct-site controls."""
from collections import Counter,defaultdict
from itertools import combinations,product
from math import gcd
from pathlib import Path
import sys
from witness import ROOT,area,equal,fill,key


def brute(n):
    pts=list(product(range(n),repeat=2))
    bit={p:1<<i for i,p in enumerate(pts)}
    lines={}
    for p,q in combinations(pts,2):
        a,b=p[1]-q[1],q[0]-p[0]
        g=gcd(a,b) if (a,b)>(0,0) else -gcd(a,b)
        a//=g;b//=g
        k=(a,b,a*p[0]+b*p[1])
        lines[k]=lines.get(k,0)|bit[p]|bit[q]
    sources=set()
    for (a,b,c),(d,e,f) in combinations(lines,2):
        den=a*e-b*d
        if den and not (e*c-b*f)%den and not (a*f-d*c)%den:
            sources.add(((e*c-b*f)//den,(a*f-d*c)//den))
    # In dimension two the hull fill is the union of the fills of triples or smaller.
    closed=[0]*(1<<len(pts))
    objs=[]
    for m in range(len(closed)):
        if m.bit_count()<=3:
            closed[m]=sum(bit[p] for p in fill([p for p in pts if m&bit[p]]))
        else:
            t=m
            while t:
                closed[m]|=closed[m^(t&-t)]
                t&=t-1
        if closed[m]==m:objs.append(m)
    pairs=defaultdict(list)
    for s in sources:
        blocks=defaultdict(int)
        for p in pts:blocks[key(s,p,False)]|=bit[p]
        seen=defaultdict(list)
        for m in objs:
            sig=tuple((m&row).bit_count() for row in blocks.values())
            for other in seen[sig]:
                if any((m^other)&~row==0 for row in lines.values()):continue
                pairs[m,other].append(s)
            seen[sig].append(m)
    best=max((len(c) for c in pairs.values() if any(area(*t) for t in combinations(c,3))),default=0)
    print(n,'convex subsets',len(objs),'maximum determining-failure source count among noncollinear configurations',best)
    assert best==(3 if n==4 else 0)


def reference(directory):
    sys.path.insert(0,str(ROOT))
    from reference.solver import solve,instance
    from reference.switch import pair
    for i,(ps,box,mode,yes) in enumerate([
        ([(-100,9),(100,9),(77,9)],(-6,-3,9,9),'all',True),
        ([(-100,9),(100,9),(77,9)],(-6,-3,9,9),'avoid',False),
        ([(0,0)],(0,0,0,1),'all',False), # background bit distinguishes the singletons
        ([(2**120,-2**120+1)],(0,1,0,1),'all',True), # lies on the anti-diagonal
        ([(2**120,-2**120+2)],(0,1,0,1),'all',False),
        ([(1,9),(-1,1),(7,3)],(0,3,0,3),'exterior',None)
    ]):
        result=solve(ps,box,directory/f'case{i}',mode)
        found=isinstance(result,tuple)
        if yes is None:
            # enumerate independent 4x4 signatures for this fixed triple
            seen=set();yes=False
            pts=list(product(range(4),repeat=2))
            for k in range(17):
                for obj in combinations(pts,k):
                    if set(obj)!=fill(obj):continue
                    sig=tuple(tuple(sorted((str(k),v) for k,v in Counter(
                        key(p,q,False) for q in obj).items())) for p in ps)
                    if sig in seen:yes=True;break
                    seen.add(sig)
                if yes:break
        assert yes==found
        if found:
            a,b=result
            assert set(a)!=set(b) and fill(a)==set(a) and fill(b)==set(b) and equal(a,b,ps,False)
        print('reference',i,'collision' if found else 'verified exclusion')
    try:instance([(0,0),(False,1)],(0,1,0,1))
    except ValueError:pass
    else:raise AssertionError('boolean coordinate accepted')
    example=dict(red=[(0,0),(2,2)],blue=[(0,2),(2,0)])
    specimen,_=pair(example)
    print('compact contains at fractional center',specimen.contains((0.5,0.5)))


if __name__=='__main__':
    for n in (2,3,4):brute(n)
    reference(Path(sys.argv[1]))
