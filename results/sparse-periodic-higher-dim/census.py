"""Apply the reviewed tangent-normal/Singular certificate to actual product groups."""
from functools import cache
from itertools import combinations, product
from pathlib import Path
from random import Random
import csv
import sys

from reference.recovery import coset_plan, Group
from importlib.util import spec_from_file_location, module_from_spec

base = Path(__file__).resolve().parent
spec = spec_from_file_location("prior", base.parent / "sparse-periodic-threshold/crosscheck/census.py")
prior = module_from_spec(spec)
spec.loader.exec_module(prior)
mat, kernel, P = prior.mat, prior.kernel, prior.P


class Grid:
    def __init__(self, ns):
        self.ns = ns
        pts = list(product(*(range(n) for n in ns)))
        self.n = len(pts)
        self.d = [[pts.index(tuple((a-b)%n for a,b,n in zip(x,y,ns))) for y in pts] for x in pts]
        self.neg = self.d[0]
        self.half = {i for i in range(1,self.n) if self.neg[i]==i}
        self.moves = [(tuple(self.d[t][j if anti else self.neg[j]] for j in range(self.n)),anti)
                      for t in range(self.n) for anti in (False,True)]

    def sig(self,s):
        return frozenset(self.d[i][j] for i in s for j in s)

    def orbit(self,s):
        return {tuple(sorted(m[i] for i in s)) for m,_ in self.moves}

    def stabilizer(self,s,cc):
        return len({(tuple(m[i] for i in s),anti and cc) for m,anti in self.moves
                    if set(m[i] for i in s)==set(s)})

    def jac(self,s,a,b,cc):
        k=len(s)
        rows=[[0]*(2*k if cc else k) for _ in range(self.n)]
        values=[0]*self.n
        for i,j in product(range(k),repeat=2):
            h=self.d[s[i]][s[j]]
            rows[h][i]+=b[j]
            rows[h][j+(k if cc else 0)]+=a[i]
            values[h]+=a[i]*b[j]
        return mat(rows),values

    def normal(self,s,h,cc):
        return mat([[h[self.d[i][j]]+(0 if cc else h[self.d[j][i]]) for j in s] for i in s])

    @cache
    def local(self,s,cc):
        rng=Random(71342)
        a,b=([rng.randrange(1,P) for _ in s] for _ in range(2))
        j,v=self.jac(s,a,b if cc else a,cc)
        assert v[0]%P
        normals=kernel(j.transpose())
        h=[sum((q+1)*u[i] for q,u in enumerate(normals))%P for i in range(self.n)]
        return j.rank(),normals,v,h

    def bound(self,s,t,cc,c):
        rank,ns,v,h=self.local(s,cc)
        k=len(s)
        if rank!=(2*k-1 if cc else k):
            return False
        if not c and self.normal(t,h,cc).rank()==k:
            return True
        matrices=[self.normal(t,h,cc) for h in ns]
        U=kernel(mat([row for H in matrices for row in H.transpose().tolist()])) if matrices else kernel(mat([[0]*k]))
        V=kernel(mat([row for H in matrices for row in H.tolist()])) if cc and matrices else U
        if not U or not V:
            return True
        cols=[]
        indices=[]
        for i,u in enumerate(U):
            for j,w in enumerate(V):
                if not cc and j<i:
                    continue
                data=[0]*self.n
                for a,b in product(range(k),repeat=2):
                    data[self.d[t[a]][t[b]]]+=u[a]*w[b]+(U[j][a]*U[i][b] if not cc and i!=j else 0)
                indices.append((i,j))
                cols.append(data)
        K=kernel(mat([[(v[0]*w[d]-v[d]*w[0])%P for w in cols] for d in range(self.n)]))
        return restricted_degree(K,U,V,indices,cc,c)

    def common_regular(self,s,t,cc,dim):
        for a in self.orbit(t):
            sites=sorted(set(s)&set(a))
            if len(sites)<2:
                continue
            rng=Random(225)
            x,z=({i:rng.randrange(1,P) for i in sites} for _ in range(2))
            if not cc:
                z=x
            if all(self.jac(b,[x.get(i,0) for i in b],[z.get(i,0) for i in b],cc)[0].rank()==dim
                   for b in (s,a)):
                return True
        return False

    @cache
    def targets(self,k):
        return [s for s in combinations(range(self.n),k) if 0 in s and s==min(self.orbit(s))]

    def classify(self,s):
        sig=self.sig(s)
        h=len(sig & self.half)
        D=(len(sig)+1+h)//2
        k=len(s)
        if D<=k:
            return D,['-']*4
        result=[]
        for cc in (False,True):
            if k<=4 and (not cc or h<=1):
                result+=['yes','yes']
                continue
            if k==3:
                result+=['no','yes']
                continue
            if not cc and max(self.ns)==2:
                periods=sum({m[i] for i in s}==set(s) for m,a in self.moves if not a)
                result+=['no' if periods>=4 else 'yes','yes']
                continue
            # Four-site theorem for many involutions reduces to model groups.
            if k==4 and self.ns not in [(2,2,2),(2,4),(2,2,3)]:
                known='no' if len(sig)<=7 else 'yes'
                result += [known,'yes']
                continue
            if not cc and (self.ns==(2,4) or (self.ns==(2,2,4) and max(s)<8)) and k==5:
                # Parity-pair coordinates in PROOF.md. The single full pair case
                # takes the ordinary certificate below.
                full=[i for i in s if i%4<2 and i+2 in s]
                if len(full)==2:
                    same_parity=(full[0]-full[1])%2==0
                    result += ['no' if same_parity else 'yes','no']
                    continue
            rank=self.local(s,cc)[0]
            targetdim=2*k-1 if cc else k
            dim=len(sig) if cc else D
            known='?'
            if dim<targetdim or (cc and dim==targetdim and self.parity(s)):
                known='no'
            elif self.bound(s,s,cc,self.stabilizer(s,cc)):
                known='yes'
            support='yes'
            if dim>=targetdim and rank!=targetdim:
                support='?'
            if rank<targetdim:
                support='?'
            for t in self.targets(k):
                if t in self.orbit(s) or self.sig(t)!=sig:
                    continue
                if self.common_regular(s,t,cc,dim):
                    support='no'
                    break
                if not (self.bound(s,t,cc,0) or self.bound(t,s,cc,0)):
                    support='?'
            if support=='?' and cc and rank==dim and k>=5:
                if any(self.sig(t)==sig and self.local(t,cc)[0]==dim
                       for t in combinations(s,k-1)):
                    # A submersion on a coordinate hyperplane gives an open
                    # ambiguity against strictly smaller rivals.
                    support='no'
            if support=='?' and k==4 and D==7:
                if all(self.sig(t)!=sig or t in self.orbit(s) for t in self.targets(k)):
                    support='yes'
            if not cc and self.ns in [(2,2,3),(2,6)] and k in (6,7):
                # The unknowns below are transported from the two exact common
                # row charts. Change cyclic-six coordinate to its CRT pair.
                def rowid(j):
                    if self.ns==(2,2,3):
                        return j
                    a,b=divmod(j,6)
                    return 6*a+3*(b%2)+b%3
                mask=[rowid(j) for j in s]
                blocks=[{i%3 for i in mask if i//3==b} for b in range(4)]
                sizes=sorted(map(len,blocks))
                if sizes==[0,1,2,3]:
                    single=next(b for b in blocks if len(b)==1)
                    pair=next(b for b in blocks if len(b)==2)
                    if single.isdisjoint(pair):
                        known=support='no'
                if sizes in ([0,1,3,3],[0,2,2,3]):
                    known=support='no'
            if known=='?':
                grp=Group(self.ns)
                pts=list(grp.points())
                coords=[pts[i] for i in s]
                hs={grp.cyclic(pts[h]) for h in sig if h}
                if coset_plan(grp,coords,hs,cc):
                    known='no'
            result += [known,support]
        return D,result

    def parity(self,s):
        # Nonidentity projective shifts have no fixed complex hyperplane for k>=4.
        return len(s)>=4

import os, subprocess
def restricted_degree(K,U,V,indices,cc,c):
    if len(K)<=1:
        if not K or c:
            return True
    # A matrix in the reduced linear space is a solution iff all its minors vanish.
    r=len(K)
    if r>16:
        return False
    Z=[[None]*len(V) for _ in U]
    for l,(i,j) in enumerate(indices):
        Z[i][j]='(' + '+'.join(f'{b[l]}*x{a}' for a,b in enumerate(K)) + ')'
        if not cc:
            Z[j][i]=Z[i][j]
    minors=[f'{Z[i][a]}*{Z[j][b]}-{Z[i][b]}*{Z[j][a]}'
            for i,j in combinations(range(len(U)),2) for a,b in combinations(range(len(V)),2)]
    if not minors:
        return False
    cmd=(f"ring R={P},("+','.join(f'x{i}' for i in range(r))+"),dp; ideal I="+
         ','.join(minors)+"; ideal G=std(I); dim(G); mult(G); quit;")
    env={**os.environ,'SINGULARHIST':os.devnull}
    out=subprocess.run(['Singular','-q'],input=cmd,text=True,capture_output=True,check=True,env=env)
    d,m=map(int,out.stdout.split())
    prior.stats['Singular']+=1
    return d==0 or (d==1 and m<=c)



if __name__=='__main__':
    reps=Path(sys.argv[1])
    writer=csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(['group','sites','orbit','D','real_known','real_sites','complex_known','complex_sites'])
    for file in sorted(reps.glob('*.txt')):
        g=Grid(tuple(map(int,file.stem.split('x'))))
        for line in file.read_text().splitlines()[1:]:
            k,m,sites=line.split()
            s=tuple(map(int,sites.split(',')))
            D,result=g.classify(s)
            writer.writerow([file.stem,sites,m,D,*result])
        sys.stdout.flush()
        Grid.targets.cache_clear()
        Grid.local.cache_clear()
