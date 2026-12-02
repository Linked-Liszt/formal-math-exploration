"""Produce or check SAT certificates for the reduced finite lemmas.
Use the tools environment (python-sat, kissat, drat-trim)."""
import argparse
import ast
from collections import defaultdict
from hashlib import sha256
from shutil import copyfileobj
import tarfile
from coverage import bound_from_manifest
from itertools import combinations,product
from math import prod
from pathlib import Path
from subprocess import run, PIPE, STDOUT
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool

HERE=Path(__file__).resolve().parent
WORK=HERE.parents[1]/'.scratch'/HERE.name/'sat'
EVIDENCE=HERE/'certificates'


def geometry(p,n,mask):
    """A cap with a prescribed mask, or a coherent cap for mask=None."""
    cnf=CNF(); ids=IDPool()
    points=list(product(range(p),repeat=2))
    v={a:ids.id(('point',a)) for a in points}
    cnf.append([v[0,0]])
    if mask is None:
        cnf.extend([[v[0,1]],[v[1,0]]])
    else:
        # Translate and scale one arbitrary nonzero secant vector.
        cnf.append([v[0,1] if s==p else v[1,s] for s in mask])
    lines=defaultdict(set)
    for a,b in combinations(points,2):
        dx,dy=((u-w)%p for u,w in zip(a,b))
        s=dy*pow(dx,-1,p)%p if dx else p
        if mask is not None and s not in mask:
            cnf.append([-v[a],-v[b]])
        else:
            lines[s,a[0] if s==p else (a[1]-s*a[0])%p].update([v[a],v[b]])
            if mask is None:
                length=min(dx,p-dx) if dx else min(dy,p-dy)
                cnf.append([-v[a],-v[b],ids.id(('length',s,length))])
    for line in lines.values():
        for triple in combinations(sorted(line),3):cnf.append([-x for x in triple])
    if mask is None:
        for s in range(p+1):
            for a,b in combinations(range(1,(p+1)//2),2):
                cnf.append([-ids.id(('length',s,a)),-ids.id(('length',s,b))])
    cnf.extend(CardEnc.atleast(list(v.values()),bound=n,vpool=ids,
                               encoding=EncType.totalizer).clauses)
    return cnf


def profiles(p,h,good):
    """CNF on finite profile domains. Every added modular implication is
    a necessary consequence of the line-sum identity, independent of DFS."""
    slopes=[s for s in range(p) if s not in good]
    L=len(slopes); d=L-2
    catalog=run([WORK/'sample_profiles',str(p),str(d),str(h)],check=True,
                stdout=PIPE,text=True).stdout
    allrows=[tuple(map(int,row.split())) for row in catalog.splitlines()]
    def centered(c):
        j=max(i for i in range(len(c)) if c[i])
        return c[j-1]==0
    domains=[[c for c in allrows if centered(c)] for _ in range(2)]+[allrows]*(L-2)
    ids=IDPool(); cnf=CNF()
    def token(i,j,a):return ids.id(('coeff',i,j,a))
    # Choosing one polynomial per slope supplies all its coefficient tokens.
    for i,cs in enumerate(domains):
        choices=[]
        for c in cs:
            sel=ids.id(('row',i,c));choices.append(sel)
            for j,a in enumerate(c):cnf.append([-sel,token(i,j,a)])
        cnf.append(choices)
        for j in range(d+1):
            for a,b in combinations(range(p),2):
                cnf.append([-token(i,j,a),-token(i,j,b)])
    if not all(domains):return cnf,[()]
    weights=[pow(prod(s-t for t in slopes if t!=s),-1,p) for s in slopes]
    # Redundant domain clauses ensure unit propagation exposes the choices
    # at the next coefficient when its higher coefficients are fixed.
    for i,cs in enumerate(domains):
        for j in range(d+1):
            groups=defaultdict(set)
            for c in cs:groups[c[j+1:]].add(c[j])
            for suffix,options in groups.items():
                cnf.append([-token(i,b,u) for b,u in enumerate(suffix,start=j+1)]
                           +[token(i,j,a) for a in sorted(options)])
    lemmas=set()
    trace=[]
    def visit(j,rows,guard):
        by=[]
        for cs in rows:
            part=defaultdict(list)
            for c in cs:part[c[j]].append(c)
            by.append(part)
        rank=L-1-j if j else L
        basis=sorted(range(L),key=lambda i:(len(by[i]),-i))[:rank]
        other=[i for i in range(L) if i not in basis]
        coefs=[[weights[k]*pow(weights[i],-1,p)*prod(
            (slopes[k]-slopes[b])*pow(slopes[i]-slopes[b],-1,p)
            for b in basis if b!=i)%p for i in basis] for k in other]
        def split(choice,path):
            if len(choice)<len(basis):
                i=basis[len(choice)]
                for v in sorted(by[i]):
                    split(choice+[v],path+[token(i,j,v)])
            else:
                a=dict(zip(basis,choice))
                cond=tuple(-token(i,j,a[i]) for i in basis)
                if j==0:
                    if (sum(choice)-2*(L-1))%p:
                        lemmas.add(cond)
                    else:
                        tup=[by[i][a[i]][0] for i in range(L)]
                        vals=[[sum(b*pow(t,k,p) for k,b in enumerate(c))%p
                               for t in range(p)] for c in tup]
                        if all(sum(g[(y-s*x)%p] for s,g in zip(slopes,vals))-2*(L-1)
                               in (0,p,2*p) for x,y in product(range(p),repeat=2)):
                            raise ValueError('feasible profile tuple')
                        lemmas.add(tuple(-ids.id(('row',i,c)) for i,c in enumerate(tup)))
                else:
                    for k,line in zip(other,coefs):
                        v=sum(x*y for x,y in zip(line,choice))%p
                        lemmas.add(cond+(token(k,j,v),))
                        if v not in by[k]:break
                        a[k]=v
                    else:
                        visit(j-1,[g[a[i]] for i,g in enumerate(by)],path)
                        return
            trace.append(tuple(-lit for lit in path))
        split([],guard)
    visit(d,domains,[])
    cnf.extend(sorted(lemmas))
    return cnf,trace


def jobs(p):
    # These reductions come from the separate exhaustive descent. Use the
    # strongest bound for each orbit, and certify its monotone consequences.
    data=defaultdict(list)
    for row in (WORK.parent/f'checks-{p}.txt').read_text().splitlines():
        kind,_,n,mask=row.split(' ',3)
        data[kind,ast.literal_eval(mask)].append(int(n))
    for (kind,mask),ns in sorted(data.items()):
        n=(min if kind=='CAP' else max)(ns)
        yield kind,n,mask
    if p!=5:yield 'CHORD',7 if p==11 else 8,None


def digest(path):return sha256(path.read_bytes()).hexdigest()


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled (omit -O and -OO).")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generate',action='store_true',help='write new proof logs and manifest')
    parser.add_argument('--prime',type=int,choices=[5,11,13],default=13)
    args=parser.parse_args();p=args.prime
    WORK.mkdir(parents=True,exist_ok=True)
    EVIDENCE.mkdir(exist_ok=True)
    run(['c++','-O3',HERE/'sample_profiles.cpp','-o',WORK/'sample_profiles'],check=True)
    manifest=[]
    path=EVIDENCE/f'manifest-{p}.txt'
    archive=EVIDENCE/f'proofs-{p}.tar.xz'
    if args.generate:
        tasks=list(jobs(p))
    else:
        saved=path.read_text()
        bound_from_manifest(p,saved)
        tasks=[]
        expected=set()
        for line in saved.splitlines():
            name=line.split()[0]
            _,kind,n,bits=name.split('-')
            mask=tuple(i for i in range(p+1) if int(bits)&(1<<i))
            tasks.append((kind.upper(),int(n),mask or None))
            expected.add(name+'.drat')
        with tarfile.open(archive,'r|xz') as bundle:
            for member in bundle:
                if member.name not in expected or not member.isfile():
                    raise ValueError('unexpected archive member')
                with (WORK/member.name).open('wb') as out:
                    copyfileobj(bundle.extractfile(member),out)
                expected.remove(member.name)
        assert not expected
    for kind,n,mask in tasks:
        bits=sum(1<<s for s in mask) if mask else 0
        name=f'{p}-{kind.lower()}-{n}-{bits}'
        if kind=='PROFILE':cnf,trace=profiles(p,n,mask)
        else:cnf,trace=geometry(p,n,mask),None
        instance=WORK/(name+'.cnf');proof=WORK/(name+'.drat')
        cnf.to_file(instance)
        if args.generate:
            if trace is not None:
                with proof.open('w') as out:
                    for clause in trace:print(*clause,0,file=out)
            else:
                status=run(['kissat','--quiet',instance,proof],stdout=PIPE)
                if status.returncode!=20:raise RuntimeError((name,status.stdout))
        checked=run(['drat-trim',instance,proof],stdout=PIPE,stderr=STDOUT)
        if b's VERIFIED' not in checked.stdout.splitlines():
            raise RuntimeError((name,checked.stdout))
        print(name,'s VERIFIED',flush=True)
        manifest.append(f'{name} {digest(instance)} {digest(proof)} s VERIFIED\n')
    record=''.join(manifest)
    bound_from_manifest(p,record)
    if args.generate:
        with tarfile.open(archive,'w:xz',preset=3) as bundle:
            for line in manifest:
                filename=line.split()[0]+'.drat'
                bundle.add(WORK/filename,arcname=filename)
        path.write_text(record)
    else:assert path.read_text()==record
if __name__=='__main__':main()
