"""Standalone exact verifier. Common hull lattice points cancel on every measured line."""
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import json


def det(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def hull(points):
    def chain(seq):
        out = []
        for p in seq:
            while len(out)>=2 and det(out[-2],out[-1],p)<=0:
                out.pop()
            out.append(p)
        return out[:-1]
    seq = sorted(set(points))
    return seq if len(seq)<2 else chain(seq)+chain(reversed(seq))


def scan(points,p,oriented=False):
    lines = Counter()
    for x,y in points:
        dx,dy = x-p[0],y-p[1]
        d = gcd(dx,dy)
        if not d:
            # Separate the constant background (occupied on every line).
            lines[None] += 1
            continue
        if not oriented and (dx<0 or (dx==0 and dy<0)):
            d = -d
        lines[dx//d,dy//d] += 1
    return lines


def verify(w,max_collinear=2):
    red,blue,src = ([tuple(p) for p in w[k]] for k in ('red','blue','sources'))
    vertices = red+blue
    assert all(type(x) is int for p in vertices+src for x in p)
    assert len(set(vertices+src))==len(vertices+src)
    assert len(hull(vertices))==len(vertices)
    assert max(sum(det(i,j,p)==0 for p in src) for i,j in combinations(src,2))==max_collinear
    for a,b in combinations(src,2):
        assert len({det(a,b,v)>0 for v in vertices})==1
        assert all(det(a,b,v)!=0 for v in vertices)
    for p in src:
        assert scan(red,p)==scan(blue,p)
        assert scan(red,p,True)==scan(blue,p,True)
        # Check a bijection directly from incidence, without direction normalization.
        hits = [[j for j,b in enumerate(blue) if det(p,a,b)==0] for a in red]
        assert all(len(row)==1 for row in hits)
        assert sorted(row[0] for row in hits)==list(range(len(blue)))
    from reference.switch import pair
    first,second=pair(w)
    assert all(first.contains(v) and not second.contains(v) for v in red)
    for p in src:
        for x,y in vertices:
            u=(x-p[0],y-p[1])
            for ray in (False,True):
                assert first.count(p,u,ray)==second.count(p,u,ray)>0
    return len(src)


if __name__=='__main__':
    for path in sorted(Path(__file__).parent.glob('*.json')):
        w=json.loads(path.read_text())
        if path.stem.startswith(('box','occupied')):
            from controls import actual
            for key,entry in w.items():
                ps,a,b=([tuple(q) for q in entry[k]] for k in ('sources','A','B'))
                actual(a,b,ps)
                assert all(0<=x<int(''.join(c for c in path.stem if c.isdigit())) for q in a+b for x in q)
                m,k,mode=key.split('/')
                assert len(ps)==int(m) and max(sum(det(i,j,q)==0 for q in ps)
                       for i,j in combinations(ps,2))==int(k)
                if mode.isdigit(): assert len(set(ps)&set(a))==int(mode)
                if mode=='exterior': assert not set(ps).intersection(a+b)
                if mode=='avoid': assert all(det(i,j,q)!=0 for i,j in combinations(ps,2) for q in a+b)
            print(path.name,len(w),'bounded rows verified')
        if 'red' in w:
            print(path.name, verify(w), 'sources verified')
    from elliptic import sharp_examples
    for n,w in sharp_examples():
        assert verify(w)==n
        print(n,'sources, exactly',2*n,'switched sites')
    from controls import main, theorem_two, figure_one
    main()
    theorem_two()
    figure_one()
    from elliptic import triple_on_line
    w=triple_on_line()
    assert verify(w,3)==7
    print('seven sources including a collinear triple verified')
