"""Validate saved representatives, then count independently by fixing the smaller
species and solving the odd-lag equations as a meet-in-the-middle subset sum.
Standard library; below 1 GiB."""
import csv
from collections import Counter,defaultdict
from itertools import combinations,product
from pathlib import Path

base=Path(__file__).resolve().parents[1]


def sites(m):
    return [i for i in range(m.bit_length()) if m>>i&1]


def census(p,cap,rows):
    grid=list(product(range(p),repeat=2))
    def number(x,y): return p*(x%p)+y%p
    transforms=[]
    for swap,sgn1,sgn2 in product((0,1),(1,-1),(1,-1)):
        for dx,dy in grid:
            transforms.append([1<<number(sgn1*(y if swap else x)+dx,sgn2*(x if swap else y)+dy)
                               for x,y in grid])
    def apply(g,S): return sum(g[a] for a in S)
    def lag(a,b): return number(grid[a][0]-grid[b][0],grid[a][1]-grid[b][1])
    dims=[i for i in range(p*p) if i<lag(0,i)]
    M=p*p
    expected=Counter()
    orbit_seen=set()
    for r in rows:
        a,b=int(r['A_mask']),int(r['B_mask'])
        A,B=sites(a),sites(b)
        assert A and B and not a&b and len(A)+len(B)<=cap
        C=Counter(lag(i,j) for i in A for j in B)
        assert all(C[d]==C[lag(0,d)] for d in dims)
        images=[(apply(g,A),apply(g,B)) for g in transforms]
        stab=[i for i,im in enumerate(images) if im==(a,b)]
        linear={i//M for i,(x,y) in enumerate(images) if (x|y)==(a|b)}
        assert 3 not in {i//M for i in stab}
        assert min(images) not in orbit_seen
        orbit_seen.add(min(images))
        measures=(len(A),len(B),int(3 in linear),int(all(i//M not in (1,2,4,7) for i in stab)),
                  int(any(0<i<M for i in stab)),sum(1<<k for k in linear),
                  sum((x|y)==(a|b) for x,y in images[:M]),len(set(images)))
        assert measures==tuple(int(r[k]) for k in ('nA','nB','union_centric','planar_chiral','joint_period',
                              'union_linear_mask','union_translation_order','labelled'))
        expected[len(A),len(B)]+=measures[-1]
    counts=Counter()
    for n in range(2,cap//2+1): # Singleton case excluded by the proved lemma.
        used=set()
        for A in combinations(range(M),n):
            am=sum(1<<a for a in A)
            if am in used: continue
            orbit={apply(g,A) for g in transforms}
            used.update(orbit)
            inv=[g for g in transforms[3*M:4*M] if apply(g,A)==am]
            others=[j for j in range(M) if j not in A]
            weights={}
            for j in others:
                c=Counter(lag(i,j) for i in A)
                weights[j]=tuple(c[d]-c[lag(0,d)] for d in dims)
            def subsets(block):
                data=[((0,)*len(dims),0,0)]
                for j in block:
                    data.extend([(tuple(x+y for x,y in zip(v,weights[j])),m|1<<j,k+1)
                                 for v,m,k in data if k<cap-n])
                return data
            left=defaultdict(list)
            mid=len(others)//2
            for v,m,k in subsets(others[:mid]): left[v].append((m,k))
            for v,m,k in subsets(others[mid:]):
                for b,t in left.get(tuple(-x for x in v),()):
                    size=k+t
                    if not n<=size<=cap-n: continue
                    B=sites(m|b)
                    if any(apply(g,B)==m|b for g in inv): continue
                    counts[n,size]+=len(orbit)
                    if n!=size: counts[size,n]+=len(orbit)
    assert counts==expected
    print(p,sum(counts.values()),flush=True)


if __name__=='__main__':
    rows=list(csv.DictReader((base/'cells.csv').open()))
    for p,cap in ((2,4),(3,9),(4,16),(5,8)):
        census(p,cap,[r for r in rows if int(r['p'])==p])
