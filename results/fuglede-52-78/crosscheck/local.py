"""Independent finite inputs for the structural reductions, with no author imports."""
from itertools import product,combinations
from math import comb
import numpy as np
from census import matrices
from terminal78 import RANGES,BAD,quotient,value
P=13
def arith():
    F=np.arange(P)
    squares={(x*x)%P for x in F if x}
    low=set(); c3=set()
    for a,b,c,d in product(range(P),repeat=4):
        vals=((a*F+b)*F+c)*F+d
        v=vals%P
        if not a and (b or c) and sum(v)<=52<=sum(v)+P*sum(v==0):
            if (b and not c) or (not b and not d):low.add((b,c,d,int(sum(v))))
        if max(v)<=9 and max(v)>6 and sum(v)==78:
            assert sum((v-6)**2)==78
            if a and not b:c3.add((a,b,c,d))
            assert a
    assert low=={(b,0,4 if b in squares else 8,52) for b in range(1,P)} and len(c3)==8
def masks():
    for family in [RANGES,BAD[:1],BAD[1:]]:
        orbits=[set() for _ in family]
        for _,f in matrices():
            for o,m in zip(orbits,family):o.add(tuple(sorted(f[i] for i in m)))
        assert len(set.union(*orbits))==sum(map(len,orbits))==comb(14,len(family[0]))
def eligible(m):
    remaining=set(combinations(range(P),m));eligible=set();triples=0
    while remaining:
        S=min(remaining);orbit={tuple(sorted((a*x+b)%P for x in S)) for a in range(1,P) for b in range(P)}
        remaining-=orbit
        # All heights on the last m-2 sites, including every scalar multiple.
        hs=np.array([(0,0,*word) for word in product(range(P),repeat=m-2)])
        slopes={(i,j):(hs[:,i]-hs[:,j])*pow(S[i]-S[j],-1,P)%P for i,j in combinations(range(m),2)}
        perm=np.sort(np.stack(list(slopes.values())),axis=0)
        valid=np.sum(perm[1:]!=perm[:-1],axis=0)<m-1
        assert any(np.all(slopes[i,j][valid]==slopes[j,k][valid]) for i,j,k in combinations(range(m),3))
        if valid.sum()>1:eligible.update(orbit)
        triples+=1
    print(m,triples,len(eligible),flush=True);return eligible
def main():
    arith();masks();assert not eligible(4)
    S=eligible(6);assert len(S)==546
    for bad in BAD:
        for Q in quotient(bad):
            for s in set(range(14))-set(bad):
                rows=[tuple(sorted((y if s==13 else x) for x,y in Q if value((x,y),s)==t)) for t in range(P)]
                assert all(len(r)==6 for r in rows) and any(r not in S for r in rows)
    print('uniform-axis eligibility checks passed',flush=True)
if __name__=='__main__':main()
