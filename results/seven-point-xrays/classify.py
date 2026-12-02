"""Color candidate supports and compute the least convex completion for each coloring."""
from collections import Counter
from itertools import combinations, product
import json, sys
from pathlib import Path
from verify import det,hull,scan


def fill(points):
    h=hull(points)
    if len(h)<2: return set(h)
    vertices=list(zip(h,h[1:]+h[:1]))
    return {p for p in product(range(min(x for x,y in h),max(x for x,y in h)+1),
                               range(min(y for x,y in h),max(y for x,y in h)+1))
            if all(det(a,b,p)>=0 for a,b in vertices)}


def complete(red,blue,fixed=frozenset()):
    a,b=red|fixed,blue|fixed
    while True:
        x,y=fill(a),fill(b)
        if x&blue or y&red: return None
        common=(x|y)-red-blue
        if a==red|common and b==blue|common: return a,b
        a,b=red|common,blue|common


def colorings(v,centers):
    # At least one triple of balanced pencils must be present.
    seen=set()
    for ps in combinations(centers,3):
        rows=[]
        for p in ps:
            blocks={}
            from census import line
            for i,q in enumerate(v): blocks.setdefault(line(p,q),set()).add(i)
            rows.extend(blocks.values())
        def visit(red,blue):
            best=None
            for row in rows:
                free=row-red-blue
                need=len(row)//2-len(row&red)
                if need<0 or need>len(free): return
                if free and (best is None or len(free)<len(best[0])):
                    best=free,need
            if best is None:
                key=frozenset(red)
                if key not in seen:
                    seen.add(key)
                    yield {v[i] for i in red}
                return
            free,need=best
            for chosen in combinations(free,need):
                take=set(chosen)
                yield from visit(red|take,blue|(free-take))
        yield from visit({0},set())


def classify(folder):
    supports={tuple(map(tuple,v)):list(map(tuple,c)) for f in sorted(folder.glob('*.json'))
              for v,c in json.loads(f.read_text())}
    witnesses={}
    frequencies=Counter()
    for v,centers in supports.items():
        # Force the first site red, using exchange of the specimens.
        for a in colorings(v,centers):
            b=set(v)-a
            ok=[p for p in centers if scan(a,p)==scan(b,p)]
            if len(ok)<3: continue
            pair=complete(a,b)
            if pair is None: continue
            f,g=pair
            frequencies[len(ok)]+=1
            for size in range(3,len(ok)+1):
                for ps in combinations(ok,size):
                    lines=list(combinations(ps,2))
                    mult=max(sum(det(i,j,p)==0 for p in ps) for i,j in lines)
                    avoid=all(det(i,j,p)!=0 for i,j in lines for p in f|g)
                    outside=not bool(set(ps)&(f|g))
                    for mode,eligible in [('all',True),('exterior',outside),('avoid',avoid)]:
                        if eligible:
                            key=f'{size}/{mult}/{mode}'
                            witnesses.setdefault(key,dict(A=sorted(f),B=sorted(g),sources=ps))
    print('valid signings by center count',frequencies)
    print('size/max-collinear/placement:',sorted(witnesses))
    return witnesses


if __name__=='__main__':
    w=classify(Path(sys.argv[1]))
    if len(sys.argv)>2: Path(sys.argv[2]).write_text(json.dumps(w,indent=1)+'\n')
