"""Regenerate CAP and CHORD by traversing parallel classes. Compare literal
clause sets, certify selected independent instances, compare projected models.
Run after the archived replay described in CROSSCHECK.md.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import subprocess
import sys

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver

D = Path(__file__).resolve().parents[1]
S = D.parents[1]/'.scratch/fuglede-finite-groups-referee'
SUB = S/'work'/D.name/'sat'


def plane_lines(p,s):
    for t in range(p):
        yield [1+p*t+y for y in range(p)] if s==p else [
            1+p*x+(s*x+t)%p for x in range(p)]


def geometry(p,n,bits):
    ids = IDPool(start_from=p*p+1)
    F = CNF()
    F.append([1])
    slopes = range(p+1)
    if bits:
        F.append([2 if s==p else p+1+s for s in slopes if bits>>s&1])
    else:
        F.extend([[2],[p+1]])
        # Match the certificate's *numbering* for literal-level comparison.
        # With first endpoint (0,0), every unsigned length is encountered.
        for x,y in list(product(range(p),repeat=2))[1:]:
            s = y*pow(x,-1,p)%p if x else p
            delta = x or y
            ids.id((s,min(delta,p-delta)))
    for s in slopes:
        for points in plane_lines(p,s):
            if bits and not bits>>s&1:
                F.extend([[-a,-b] for a,b in combinations(points,2)])
                continue
            F.extend([[-a,-b,-c] for a,b,c in combinations(points,3)])
            if not bits:
                for i,j in combinations(range(p),2):
                    F.append([-points[i],-points[j],ids.id((s,min(j-i,p-j+i)))])
        if not bits:
            for a,b in combinations(range(1,(p+1)//2),2):
                F.append([-ids.id((s,a)),-ids.id((s,b))])
    F.extend(CardEnc.atleast(range(1,p*p+1),n,vpool=ids,encoding=EncType.totalizer).clauses)
    return F


def drat(name,F):
    file, proof = S/(name+'.cnf'), S/(name+'.drat')
    F.to_file(file)
    assert subprocess.run(['cadical','-q',file,proof],stdout=subprocess.DEVNULL).returncode==20
    assert b's VERIFIED' in subprocess.run(['drat-trim',file,proof],capture_output=True).stdout.splitlines()
    print(name,'CaDiCaL / VERIFIED',flush=True)


def normalized(F):
    return Counter(tuple(sorted(c)) for c in F.clauses)


def projected(F,n):
    out=set()
    with Solver(bootstrap_with=F) as sol:
        while sol.solve():
            m=tuple(i for i in sol.get_model() if 0<abs(i)<=n)
            out.add(frozenset(i for i in m if i>0))
            sol.add_clause([-i for i in m])
    return out


if __name__=='__main__':
    for p in (5,11,13):
        for line in (D/'certificates'/f'manifest-{p}.txt').read_text().splitlines():
            name=line.split()[0]
            _,kind,n,b=name.split('-')
            if kind=='profile':
                continue
            F=geometry(p,int(n),int(b))
            assert normalized(F)==normalized(CNF(from_file=str(SUB/(name+'.cnf')))),name
            print(name,'clause multiset equal',flush=True)
            if name in ('13-cap-5-8207','13-cap-6-8255','13-chord-8-0'):
                drat(name,F)
    # Compare both feasible encodings on all projected point assignments.
    sys.path.insert(0,str(D))
    import certify
    for n in (3,4):
        a=projected(geometry(5,n,35),25)
        b=projected(certify.geometry(5,n,(0,1,5)),25)
        assert a==b and bool(a)==(n==3)
        print('5-cap',n,len(a))
    for name in ('13-profile-6-8383','13-profile-4-8335'):
        drat(name,CNF(from_file=str(SUB/(name+'.cnf'))))
    empty=S/'empty.drat'
    empty.write_bytes(b'')
    msg=subprocess.run(['drat-trim',SUB/'5-cap-4-35.cnf',empty],capture_output=True).stdout
    assert b's NOT VERIFIED' in msg.splitlines()
