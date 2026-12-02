"""Exact projection compatibility for the last 78-point cases."""
from functools import cache
from itertools import combinations, permutations, product
from projections import BAD_MASKS, grids, section
from rows import affine_images

P=13
SIX_MASKS=((0,1,2,3,7,13),(0,1,2,3,4,13),(0,1,2,3,5,13),
           (0,1,2,3,8,13),(0,1,2,6,9,13))

@cache
def tag(sites):
    return min(affine_images(sites))

def slope(u,v):
    x=(u[0]-v[0])%P
    return (u[1]-v[1])*pow(x,-1,P)%P if x else P

def intercept(u,s):
    return (u[0] if s==P else u[1]-s*u[0])%P

def scaled(row,a):
    return tuple(sorted(x*a%P for x in row))

def centered(row):
    if not row:
        return ()
    mean=sum(row)*pow(len(row),-1,P)%P
    return tuple(sorted((v-mean)%P for v in row))

def rich_families():
    """Marked rich line direction, empty slice t=0 and four sites at t=1."""
    families=set()
    for bad in BAD_MASKS:
        for grid in grids(bad):
            for s in bad:
                rows=[section(grid,s,t) for t in range(P)]
                if max(map(len,rows))<11:
                    continue
                zero=rows.index(())
                for unit in range(1,P):
                    viewed=[centered(rows[(zero+t*unit)%P]) for t in range(P)]
                    if len(viewed[1])==4:
                        families.add(min(tuple(scaled(row,a) for row in viewed)
                                         for a in range(1,P)))
    return sorted(families)

def three_projections(family):
    """A third linear projection of the centered permutation on a slice."""
    for a,b in product(range(1,P),repeat=2):
        for row in family:
            if len(row) not in (2,3,4):
                continue
            for ys in permutations(row):
                if scaled(row,1)!=tuple(sorted((a*x+b*y)%P for x,y in zip(row,ys))):
                    continue
                pts=list(zip(row,ys))
                if len(pts)==4 and len({slope(pts[0],v) for v in pts[1:]})==1:
                    continue
                break
            else:
                break
        else:
            yield a,b

@cache
def sequences():
    values=set()
    for bad in BAD_MASKS[1:]:
        for grid in grids(bad):
            for s in set(range(14))-set(bad):
                q=[tag(section(grid,s,t)) for t in range(P)]
                for a,b in product(range(1,P),range(P)):
                    values.add(tuple(q[(a*t+b)%P] for t in range(P)))
    return sorted(values)

def signatures(mask):
    axes=sorted(set(range(14))-set(mask))
    rows=set()
    def extend(base,candidates):
        if len(base)==6:
            rows.add(tuple(tag(tuple(sorted(intercept(v,s) for v in base))) for s in axes))
            return
        for i,u in enumerate(candidates):
            rr=[slope(u,v) for v in base]
            if max(map(rr.count,rr))<4:
                extend(base+(u,),[v for v in candidates[i+1:] if slope(v,u) in mask])
    for s in mask:
        base=((0,0),(0,1) if s==P else (1,s))
        candidates=[q for q in product(range(P),repeat=2)
                    if q not in base and all(slope(q,v) in mask for v in base)]
        extend(base,candidates)
    return sorted(rows)

def domains(rows,seq):
    return [[q for q in seq if set(q)<=allowed] for j in range(len(rows[0]))
            for allowed in [{r[j] for r in rows}]]

def join(rows,seq,n_axes):
    dom=domains(rows,seq)
    def visit(indices,options):
        if not indices:
            return True
        j,*rest=indices
        for q in dom[j]:
            new=[[r for r in opts if r[j]==v] for opts,v in zip(options,q)]
            if all(new) and visit(rest,new):
                return True
        return False
    for axes in combinations(range(len(dom)),n_axes):
        if visit(sorted(axes,key=lambda j:len(dom[j])),[rows]*P):
            return True
    return False

def check():
    families=rich_families()
    assert len(families)==2 and len({tuple(map(len,f)) for f in families})==2
    for f in families:
        assert not list(three_projections(f))
    seq=sequences()
    assert len(seq)==260
    for mask,n in zip(SIX_MASKS,[10,28,2,38,74]):
        rows=signatures(mask)
        assert len(rows)==n and not join(rows,seq,6)
        print('common slopes',mask,'six-site signatures',n,flush=True)

if __name__=='__main__':
    check()
