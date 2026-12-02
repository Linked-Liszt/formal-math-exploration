"""Exact fixed-source decision. Standard Python with kissat and drat-trim on PATH.
Sources are integer pairs and box bounds are inclusive integers. Formula literals are integer DIMACS identifiers.
"""
from collections import defaultdict
from itertools import product
from math import gcd
from pathlib import Path
import hashlib, subprocess, json
if __package__:
    from .lattice import integer
else:
    from lattice import integer


def _primitive(x,y):
    d=gcd(x,y)
    return x//d,y//d


class Formula:
    def __init__(self):
        self.n=0
        self.clauses=[]

    def var(self):
        self.n+=1
        return self.n

    def _equivalent_counts(self,left,right):
        # Sort Boolean values using insertion comparators (hi=OR, lo=AND).
        def sort(bits):
            out=[]
            for carry in bits:
                for j,x in enumerate(out):
                    hi,lo=self.var(),self.var()
                    self.clauses.extend([[-x,hi],[-carry,hi],[x,carry,-hi],
                                         [x,-lo],[carry,-lo],[-x,-carry,lo]])
                    out[j],carry=hi,lo
                out.append(carry)
            return out
        for i,j in zip(sort(left),sort(right)):
            self.clauses.extend([[-i,j],[i,-j]])

    def convex(self,pts,occ):
        pts = [tuple(integer(v, "point") for v in pt) for pt in pts]
        occ = [integer(v, "occupancy literal") for v in occ]
        for q,(x,y) in enumerate(pts):
            dirs={_primitive(u-x,v-y) for u,v in pts if (u,v)!=(x,y)}
            options=[]
            for a,b in sorted(dirs or {(1,0)}):
                switch=self.var()
                options.append(switch)
                for j,(u,v) in enumerate(pts):
                    dx,dy=u-x,v-y
                    cross=a*dy-b*dx
                    if j!=q and (cross<0 or (cross==0 and a*dx+b*dy<0)):
                        self.clauses.append([-switch,-occ[j]])
            self.clauses.append([occ[q],*options])

    def write(self,path):
        path = Path(path)
        with path.open('w') as f:
            print('p cnf',self.n,len(self.clauses),file=f)
            for c in self.clauses: print(*c,0,file=f)


def instance(sources,box,mode='all'):
    """box=(xmin,xmax,ymin,ymax), inclusive. Modes all, exterior, avoid."""
    sources=[tuple(integer(x,"source coordinate") for x in p) for p in sources]
    box=tuple(integer(x,"box bound") for x in box)
    if (not sources or len(set(sources))!=len(sources) or
        any(len(p)!=2 or any(type(x) is not int for x in p) for p in sources)):
        raise ValueError('distinct integer sources required')
    if len(box)!=4 or any(type(x) is not int for x in box):
        raise ValueError('box requires four integers')
    x0,x1,y0,y1=box
    if x0>x1 or y0>y1 or mode not in ('all','exterior','avoid'):
        raise ValueError('invalid box or mode')
    pts=list(product(range(x0,x1+1),range(y0,y1+1)))
    f=Formula()
    a,b=([f.var() for _ in pts] for _ in range(2))
    diff=[]
    for i,j in zip(a,b):
        d=f.var()
        f.clauses.extend([[-d,i],[-d,-j]])
        diff.append(d)
    f.clauses.append(diff) # exchange A,B if necessary
    for k,p in enumerate(sources):
        rows=defaultdict(list)
        for j,(x,y) in enumerate(pts):
            dx,dy=x-p[0],y-p[1]
            if dx==dy==0:
                f._equivalent_counts([a[j]],[b[j]])
            else:
                u,v=_primitive(dx,dy)
                rows[min((u,v),(-u,-v))].append(j)
            if (mode!='all' and (x,y)==p) or mode=='avoid' and any(
                    dx*(t[1]-p[1])==dy*(t[0]-p[0]) for t in sources[:k]):
                f.clauses.extend([[-a[j]],[-b[j]]])
        for row in rows.values():
            f._equivalent_counts([a[j] for j in row],[b[j] for j in row])
    for occ in (a,b): f.convex(pts,occ)
    return f,pts,a,b


def checked(run):
    # Upstream drat-trim returns 1 for a contradiction detected while parsing.
    code = integer(run.returncode, "process return code")
    trivial=code==1 and 'c trivial UNSAT' in run.stdout.splitlines()
    return (code==0 or trivial) and 's VERIFIED' in run.stdout.splitlines()


def solve(sources,box,directory,mode='all'):
    """Return two point lists or the path to a checked DRAT certificate.

    Use a new output directory per call. The DIMACS instance is alongside the proof.
    """
    sources = [tuple(integer(v, "source coordinate") for v in pt) for pt in sources]
    box = tuple(integer(v, "box bound") for v in box)
    sources=list(sources)
    f,pts,a,b=instance(sources,box,mode)
    dest=Path(directory)
    dest.mkdir(parents=True,exist_ok=False)
    cnf,proof=dest/'instance.cnf',dest/'proof.drat'
    f.write(cnf)
    run=subprocess.run(['kissat',str(cnf),str(proof)],capture_output=True,text=True)
    if run.returncode==10:
        pos={int(x) for l in run.stdout.splitlines() if l.startswith('v ')
             for x in l.split()[1:] if int(x)>0}
        return tuple([p for p,i in zip(pts,occ) if i in pos] for occ in (a,b))
    if run.returncode!=20: raise RuntimeError(run.stderr or run.stdout)
    replay=subprocess.run(['drat-trim',str(cnf),str(proof)],capture_output=True,text=True)
    if not checked(replay):
        raise RuntimeError(replay.stdout+replay.stderr)
    info=dict(sources=sources,box=box,mode=mode,verdict='s VERIFIED',
              sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (cnf,proof)})
    (dest/'verdict.json').write_text(json.dumps(info,indent=2)+'\n')
    return proof
