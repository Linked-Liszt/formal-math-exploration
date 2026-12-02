"""Generate one refutation of all unoccupied census cells with m=3,4,5 (or larger)."""
from itertools import combinations,product
from pathlib import Path
import sys,json,hashlib,subprocess
from census import line
from reference.solver import Formula,checked


def write(n,folder,positive,dest,generate_only=False):
    supports={tuple(map(tuple,v)):tuple(sorted(map(tuple,c))) for f in folder.glob('*.json')
              for v,c in json.loads(f.read_text())}
    pts=list(product(range(n),repeat=2))
    f=Formula()
    a,b=([f.var() for p in pts] for k in range(2))
    for occ in (a,b): f.convex(pts,occ)
    diff=[]
    for i,j in zip(a,b):
        d=f.var()
        f.clauses.extend([[-i,-j,-d],[i,j,-d],[-i,j,d],[i,-j,d]])
        diff.append(d)
    cases=[]
    for v,cs in sorted(supports.items()):
        branches=[]
        for m in range(3,min(7,len(cs))+1):
            for ps in combinations(cs,m):
                lines={line(p,q) for p,q in combinations(ps,2)}
                mult=max(sum(x*p[0]+y*p[1]==c for p in ps) for x,y,c in lines)
                for mode in ('all','exterior','avoid'):
                    if f'{m}/{mult}/{mode}' in positive: continue
                    if mode=='exterior': forbidden=set(ps)
                    elif mode=='avoid':
                        forbidden={p for p in pts if any(x*p[0]+y*p[1]==c for x,y,c in lines)}
                    else: forbidden=set()
                    if forbidden.intersection(v): continue
                    g=f.var()
                    branches.append(g)
                    for j,p in enumerate(pts):
                        if p in forbidden: f.clauses.extend([[-g,-a[j]],[-g,-b[j]]])
                    for p in ps:
                        rows={}
                        for q in v: rows.setdefault(line(p,q),[]).append(a[pts.index(q)])
                        for row in rows.values():
                            # Exactly half of the difference sites on each line red.
                            for group in combinations(row,len(row)//2+1):
                                f.clauses.extend([[-g,*group],[-g,*(-j for j in group)]])
                    break # exclusion in a less restrictive mode implies the later modes
        if branches:
            case=f.var()
            cases.append(case)
            f.clauses.append([-case,*branches])
            for q,d in zip(pts,diff): f.clauses.append([-case,d if q in v else -d])
    f.clauses.append(cases)
    dest.mkdir(parents=True,exist_ok=True)
    cnf,drat=dest/'residual.cnf',dest/'residual.drat'
    f.write(cnf)
    if generate_only: return cnf
    solve=subprocess.run(['kissat',str(cnf),str(drat)],capture_output=True,text=True)
    if solve.returncode!=20: raise RuntimeError(solve.stdout[-2000:])
    check=subprocess.run(['drat-trim',str(cnf),str(drat)],capture_output=True,text=True)
    assert checked(check), check.stdout+check.stderr
    data={'side':n,'cases':len(cases),'verdict':'s VERIFIED','variables':f.n,'clauses':len(f.clauses),
          'sha256':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (cnf,drat)}}
    print(json.dumps(data,indent=2))
    (dest/'verdict.json').write_text(json.dumps(data,indent=2)+'\n')


if __name__=='__main__':
    write(int(sys.argv[1]),Path(sys.argv[2]),json.loads(Path(sys.argv[3]).read_text()),Path(sys.argv[4]),sys.argv[5:]==["--cnf-only"])
