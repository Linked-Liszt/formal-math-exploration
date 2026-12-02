"""Use auxiliary generators only as coordinate inputs to the independent checker."""
import importlib.util
import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations,product
from pathlib import Path
from witness import ROOT,switch,hull,fill,equal,key,edges


def module(name):
    spec=importlib.util.spec_from_file_location('author_'+name,ROOT/(name+'.py'))
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def actual(a,b,ps):
    assert fill(a)==set(a) and fill(b)==set(b) and set(a)!=set(b) and equal(a,b,ps,False)


def two_source_domains():
    sources=[(0,0),(1,1)]
    allowed=[(x,y) for x,y in product(range(-1,3),range(4)) if x!=y]
    seen=[set(),set()]
    for k in range(2,len(allowed)+1):
        for sites in combinations(allowed,k):
            if set(sites)!=fill(sites): continue
            cuts=[]
            for (x,y),(u,v) in edges(hull(sites)):
                a,b=x-y,u-v
                if a*b<0: cuts.append(x+Fraction(a,u-v-a)*(x-u))
            for i,eligible in enumerate((any(0<=x<=1 for x in cuts),any(x<0 or x>1 for x in cuts))):
                if eligible:
                    sig=tuple(frozenset(Counter(key(p,q,False) for q in sites).items()) for p in sources)
                    assert sig not in seen[i]
                    seen[i].add(sig)
    assert [len(s) for s in seen]==[40,40]


def main():
    two_source_domains()
    sys.path.append(str(ROOT))
    elliptic=module('elliptic')
    for n,w in list(elliptic.sharp_examples())+[(7,elliptic.triple_on_line())]:
        r,b,s=([tuple(q) for q in w[key]] for key in ('red','blue','sources'))
        assert len(r)==len(b)==len(s)==n
        switch(r,b,s,max_collinear=3 if n==7 else 2)
    r,b,s=module('controls').projective_six()
    switch(r,b,s,max_collinear=6)
    actual([(2,0),(3,0),(3,1)],[(3,0),(4,0),(3,1)],[(0,0),(1,0)])
    actual([(2,3),(-1,-2)],[(3,6),(-2,-3)],[(0,0),(1,0)])
    for k in (2,3,4):
        actual([(k,k),(k-k*k,1-k*k)],[(k,k+1),(k-k**3,k-k**3)],[(0,0),(k,0)])
    v=hull([(2,2),(3,3),(3,4),(9,12)])
    actual(fill(v)-set(v[::2]),fill(v)-set(v[1::2]),[(0,0),(1,0)])
    v=hull([(2*x,2*y) for x,y in [(42,84),(70,70),(30,60),(35,35),(60,30),(84,42)]])
    actual(fill(v)-set(v[::2]),fill(v)-set(v[1::2]),[(0,0),(420,0),(0,420),(105,105)])
    # Refill the two specimen hulls separately to expose the incorrect alternative.
    w=json.loads((ROOT/'three.json').read_text())
    r,b,s=([tuple(q) for q in w[k]] for k in ('red','blue','sources'))
    stretch=lambda seq:[(7-2*x+y,-4+y) for x,y in seq]
    common=fill(r+b)
    a,b=fill(stretch(common-set(b))),fill(stretch(common-set(r)))
    print('separate refills:',len(a),len(b),'equal?',equal(a,b,stretch(s),False))
    assert not equal(a,b,stretch(s),False)
    print('supplementary witnesses passed')


if __name__=='__main__':main()
