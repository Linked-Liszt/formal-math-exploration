"""Known spectral witnesses through the real encoders with their normalizations."""
from itertools import combinations
from pathlib import Path
import subprocess
import sys
from geometry import pair, delta, dot, field, grid, intercept, profiles, result, scratch, row_data
from instances import cap

sys.path.insert(0,str(result))
import certify
import certify_profiles as cp
import certify_triples as ct
import certify_lift as cl

def sat(f,name):
    path=scratch/(name+'.cnf')
    f.to_file(path)
    for solver in ('kissat','cadical'):
        assert subprocess.run([solver,'-q',path],capture_output=True).returncode==10
    # An empty DRAT may verify some trivial UNSATs but must never verify a SAT.
    empty=scratch/'empty.drat'
    empty.write_bytes(b'')
    checked=subprocess.run(['drat-trim',path,empty],capture_output=True)
    assert b's VERIFIED' not in checked.stdout.splitlines()

def unpinned(f,name):
    path=scratch/(name+'.cnf')
    f.to_file(path)
    run=subprocess.run(['cadical','-q',path],capture_output=True,text=True)
    assert run.returncode==10
    return {int(i) for line in run.stdout.splitlines() if line.startswith('v ') for i in line.split()[1:] if int(i)>0}

def complete(support):
    missing=next(s for s,c in enumerate(profiles(support,13)) if len(c)==len(support))
    used={intercept(missing,v) for v in support}
    points=[(*v,0) for v in support]
    for t in set(field)-used:
        points.append((*next(v for v in grid if intercept(missing,v)==t),1))
    n=(1,0) if missing==13 else (-missing,1)
    assert pair(13,points,[(t*n[0],t*n[1],0) for t in field])

def slice_and_cap():
    missing=next(s for s,c in enumerate(profiles(cap,13)) if len(c)==7)
    n=(1,0) if missing==13 else (-missing,1)
    E=[(*v,0) for v in cap]
    # Put the remaining points in another slice, so z=0 cuts out precisely the cap.
    for t in set(field)-{dot(n,v)%13 for v in cap}:
        x,y=next(v for v in grid if dot(n,v)%13==t)
        E.append((x,y,1))
    assert pair(13,E,[(t*n[0],t*n[1],0) for t in field])
    good={i for i,c in enumerate(profiles(cap,13)) if max(c.values())==2}
    for mask,sites in certify.cases(len(good),7,2):
        if mask==good:
            f=certify.generate(mask,sites,7,2)
            model=unpinned(f,'slice-discovery')
            complete(list(cap[:3])+[v for i,v in enumerate(sites,1) if i in model])
            for i,v in enumerate(sites,1): f.append([i if v in cap else -i])
            sat(f,'slice-graph')
            break
    else: raise AssertionError('missing normalized triangle')
    f,variables=ct.generate()
    model=unpinned(f,'cap-discovery')
    support=[v for v,i in variables.items() if i in model]
    complete(list(cap[:3])+[v for v in support if v not in cap[:3]][:4])
    for v,i in variables.items(): f.append([i if v in cap else -i])
    sat(f,'cap-graph')
    print('tile with exact 7-site slice accepted in both encodings')

def lift():
    # Thirteen sites on two skew lines, x a bijection. One row has two sites.
    E=[(x,x,0) if x<6 else (x,x-1,x-4) for x in field]  # x,t,height
    assert pair(13,E,[(u,0,0) for u in field])
    rows=[(t,[x for x,s,h in E if s==t]) for t in range(12)]
    R=row_data()[1]
    f=cl.generate(rows,R)
    heights={(x,t):h for x,t,h in E}
    xs=[(x,t) for t,row in rows for x in row]
    model=unpinned(f,'lift-discovery')
    solution=[(x,t,next(h for h in field if 13*i+h+1 in model)) for i,(x,t) in enumerate(xs)]
    assert pair(13,solution,[(t,0,0) for t in field])
    for i,site in enumerate(xs): f.append([13*i+heights[site]+1])
    sat(f,'full-lift-graph')
    print('all 13 heights accepted')

def profile():
    E=[(x,pow(x,7,13)) for x in field]
    assert pair(13,[(*v,0) for v in E],[(u,0,0) for u in field])
    classes=profiles(E,13)
    mask=tuple(s for s,c in enumerate(classes) if len(c)==13)
    H=max(max(c.values()) for c in classes)
    # Record whether the full tree visits a translation of our graph.
    grids={bytes(int(((x-a)%13,(y-b)%13) in E) for x,y in grid) for a,b in grid}
    real=cp.grid_from_rows
    seen=set()
    def observe(*args):
        q=real(*args)
        if q in grids: seen.add(q)
        return q
    cp.grid_from_rows=observe
    try:
        print('starting unpinned table',mask,H,flush=True)
        f,n=cp.table_cnf(mask,H,1,set())
    finally:
        cp.grid_from_rows=real
    assert len(seen)==1
    sat(f,'full-profile-graph')
    print('uncut catalogue and two rotations',n,'models, target translation found')

if __name__=='__main__':
    slice_and_cap()
    lift()
    profile()
