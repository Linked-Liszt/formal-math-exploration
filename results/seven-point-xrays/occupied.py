"""Realizable numbers of occupied sources for noncollinear source tuples."""
import json,sys
from pathlib import Path
from itertools import combinations
from verify import scan,det
from classify import colorings,complete


def run(n,folder):
    records={tuple(map(tuple,v)):list(map(tuple,c)) for f in folder.glob('*.json')
             for v,c in json.loads(f.read_text())}
    found={}
    for v,c in records.items():
        for a in colorings(v,c):
            b=set(v)-a
            if complete(a,b) is None: continue
            ok=[p for p in c if scan(a,p)==scan(b,p)]
            for m in range(3,len(ok)+1):
                for ps in combinations(ok,m):
                    mult=max(sum(det(i,j,q)==0 for q in ps) for i,j in combinations(ps,2))
                    if mult==m: continue
                    for k in range(m+1):
                        if (m,mult,k) in found: continue
                        for inside in combinations(ps,k):
                            sites=v+inside
                            if any(max(p[i] for p in sites)-min(p[i] for p in sites)>=n for i in (0,1)):
                                continue
                            fg=complete(a,b,set(inside))
                            if fg is not None and len(set(ps)&fg[0])==k:
                                allpts=fg[0]|fg[1]
                                offset=tuple(min(p[i] for p in allpts) for i in (0,1))
                                def moved(pts):
                                    return sorted((x-offset[0],y-offset[1]) for x,y in pts)
                                found[m,mult,k]=dict(sources=moved(ps),A=moved(fg[0]),B=moved(fg[1]))
                                break
    print('m / largest collinear subset / number occupied',sorted(found))
    return {'/'.join(map(str,k)):v for k,v in found.items()}


if __name__=='__main__':
    w=run(int(sys.argv[1]),Path(sys.argv[2]))
    if len(sys.argv)>3: Path(sys.argv[3]).write_text(json.dumps(w,indent=1)+'\n')
