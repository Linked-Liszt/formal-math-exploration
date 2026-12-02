"""Enumerate all cross-ratio compatible normalized baseline sets."""
from itertools import combinations, permutations
from fractions import Fraction as Q
from math import gcd

def orbit(r):
    return {r,1/r,1-r,1/(1-r),r/(r-1),(r-1)/r}

def bracket(p,q):
    x,y = p
    u,v = q
    return x*v-y*u

def ratio(a,b,c,d):
    return Q(bracket(a,c)*bracket(b,d),bracket(a,d)*bracket(b,c))

def check():
    from pathlib import Path
    import sys
    sys.path.insert(0,str(Path(__file__).parent/'reference'))
    from baseline import H,transforms,projective_frame,Matrix
    bad = set.union(*(orbit(Q(i)) for i in (2,3,4)))
    extra = sorted((r.numerator,r.denominator) for r in bad)
    base = ((1,0),(0,1),(1,1))
    # Normalizing a,b,c to infinity,0,1 sends each other point to ratio(a,b,c,p).
    images = set()
    for a,b,c in permutations(H,3):
        images.add(frozenset(ratio(a,b,c,p) for p in H if p not in (a,b,c)))
    counts=[]
    for k in (1,2,3,4):
        valid=0
        for t in combinations(extra,k):
            if all(ratio(*v) in bad for v in combinations(base+t,4)):
                assert any({Q(*p) for p in t}<=s for s in images)
                valid+=1
        counts.append(valid)
    assert not counts[-1]
    print('normalized compatible extra-point sets of sizes 1,2,3,4:',counts)
    print('distinct normalized hexads:',len(images))
    five=(-3,-1,0,1,3)
    completions=[sum(1 for _ in transforms(S)) for S in combinations(five,4)]
    assert completions==[12,36,0,36,12] and not list(transforms(five))
    print('finite completion counts for the five quartets:',completions)
    for subset in [(-3,-1,1,3),five]:
        sets=set()
        for triple in permutations(H,3):
            T=projective_frame([(t,1) for t in subset[:3]])*projective_frame(triple).inv()
            images=[T*Matrix(p) for p in H]
            finite=frozenset(Q(x,y) for x,y in images if y)
            if set(subset)<=finite:
                sets.add(finite)
        assert sets=={frozenset(five)}


if __name__=='__main__':check()
