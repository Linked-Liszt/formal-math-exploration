"""Generate geometry CNFs independently; compare multisets or DIMACS hashes."""
import json
from collections import Counter,defaultdict
from hashlib import sha256
from itertools import combinations, permutations, product
from pysat.card import CardEnc, EncType
from pysat.formula import CNF
from geometry import field, grid, intercept, normal, normals, dot, delta, scratch, result, row_data

certs=result/'certificates'
triangle=((0,0),(1,0),(0,1))
cap=triangle+((1,1),(2,4),(2,5),(3,5))
primitives=[(s,t) for s in range(14) for t in field]
affine_lines={(s,t):set(v for v in grid if intercept(s,v)==t) for s,t in primitives}

def slice_instances():
    total=0
    for k,n,h in [(4,6,6),(5,7,3),(5,8,5),(7,8,3),(8,10,3),(9,11,4)]:
        records=json.loads((certs/f'k{k}-n{n}-h{h}.json').read_text())
        expected={bits:digest for bits,digest,*_ in records}
        for extra in combinations(range(1,12),k-3):
            mask={0,12,13,*extra}
            good_lines=[affine_lines[s,t] for s,t in primitives if s in mask]
            allowed={v:set.union(*(line for line in good_lines if v in line))-{v} for v in grid}
            sites=sorted(set.intersection(*(allowed[v] for v in triangle))-set(triangle))
            variable={v:i+1 for i,v in enumerate(sites)}
            f=CNF()
            for a,b in combinations(sites,2):
                if b not in allowed[a]:
                    f.append([-variable[a],-variable[b]])
            for line in good_lines:
                need=h+1-len(line.intersection(triangle))
                for group in combinations(sorted(line.intersection(sites)),need):
                    f.append([-variable[v] for v in group])
            if len(sites)<n-3: f.append([])
            else: f.extend(CardEnc.atleast(list(variable.values()),n-3,encoding=EncType.totalizer).clauses)
            path=scratch/'referee-slice.cnf'
            f.to_file(path)
            assert sha256(path.read_bytes()).hexdigest()==expected.pop(sum(1<<s for s in mask))
            total+=1
        assert not expected
    print('slice DIMACS hashes',total)

def unsigned(a,b):
    return min(delta(a,b),delta(b,a))

def orbit():
    # Exhaust the affine frames by solving the individual coordinate decompositions.
    out=set()
    for o,u,v in permutations(cap,3):
        lookup={tuple((c+i*(e-c)+j*(f-c))%13 for c,e,f in zip(o,u,v)):(i,j) for i,j in grid}
        out.add(tuple(sorted(lookup[x] for x in cap)))
    assert len(out)==210
    return out

def match(clauses,path):
    def inventory(rows): return Counter(tuple(sorted(c)) for c in rows)
    actual=CNF(from_file=str(path))
    assert inventory(clauses)==inventory(actual.clauses)
    print(path.name,len(actual.clauses),'clauses match')

def cap_instance():
    var={v:i+1 for i,v in enumerate(grid)}
    f=[[var[v]] for v in triangle]
    ids={}
    for a,b in combinations(grid,2):
        w=unsigned(a,b)
        v=ids.setdefault(w,170+len(ids))
        f.append([-var[a],-var[b],v])
    for u,v in combinations(ids,2):
        if normal(u)==normal(v): f.append([-ids[u],-ids[v]])
    for line in affine_lines.values():
        for group in combinations(line,3):
            f.append([-var[v] for v in group])
    f.extend(CardEnc.atleast(list(var.values()),7,top_id=max(ids.values()),encoding=EncType.totalizer).clauses)
    for support in orbit():
        f.append([-var[v] for v in support])
    match(f,scratch/'caps.cnf')
    # Every possible triple-parameter pair, and every lift of the unique orbit.
    triples=list(combinations(field,3))
    step={tuple(sorted(((c-d)%13,c,(c+d)%13))):d for c in field for d in range(1,7)}
    low=0
    for a,b in product(triples,repeat=2):
        if len({(x-y)%13 for x in a for y in b})<=5:
            assert step[a]==step[b]
            low+=1
    for h in field:
        points=[(x,y,(z+t)%13) for (x,y),z in zip(cap,(0,0,0,0,h,h,h)) for t in (-1,0,1)]
        ds={normal(delta(a,b)) for a,b in combinations(points,2)}
        assert max(sum(dot(d,n)%13==0 for d in ds) for n in normals)==12
    print('small triple difference sets',low)

def lift_instance():
    rows,R=row_data()
    sites=[(x,t) for t,xs in rows for x in xs]
    var={(x,t,h):13*i+h+1 for i,(x,t) in enumerate(sites) for h in field}
    dirs={d:len(var)+i+1 for i,d in enumerate(normals)}
    f=[]
    for x,t in sites:
        vs=[var[x,t,h] for h in field]
        f.append(vs)
        f.extend([[-a,-b] for a,b in combinations(vs,2)])
    f.extend([[var[xs[0],t,0]] for t,xs in rows[:2]])
    for t,xs in rows:
        for subset in combinations(xs,4):
            for s,b in product(R,field):
                f.append([-var[x,t,(s*x+b)%13] for x in subset])
    for (x,t),(u,s) in combinations(sites,2):
        for h,z in grid:
            d=normal((x-u,h-z,t-s))
            row=[-var[x,t,h],-var[u,s,z]]
            if s!=t or d[1] in R: row.append(dirs[d])
            f.append(row)
    top=max(dirs.values())
    for n in normals:
        cnf=CardEnc.atmost([v for d,v in dirs.items() if dot(n,d)%13==0],8,
                          top_id=top,encoding=EncType.totalizer)
        f.extend(cnf.clauses)
        top=cnf.nv
    match(f,scratch/'lift.cnf')

if __name__=='__main__':
    slice_instances()
    cap_instance()
    lift_instance()
