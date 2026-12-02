"""Independently rebuild the geometric data for the order-78 terminal tests."""
from functools import cache
from itertools import combinations, product
from audit_quotients import audit
from coupling import BAD_MASKS, SIX_MASKS, signatures, sequences, rich_families

P = 13
plane = list(product(range(P), repeat=2))
all_slopes = set(range(P+1))

def slope(a,b):
    x = (a[0]-b[0])%P
    return (a[1]-b[1])*pow(x,-1,P)%P if x else P

def line_value(q,s):
    return q[0] if s==P else (q[1]-s*q[0])%P

@cache
def label(sites):
    # A least affine image starts with 0 and 1. Try which two sites map there.
    return min(tuple(sorted((x-a)*pow(b-a,-1,P)%P for x in sites))
               for a in sites for b in sites if a!=b)

def normalized_sets(mask):
    tri=((0,0),(1,0),(0,1))
    allowed=[q for q in plane if q not in tri and all(slope(v,q) in mask for v in tri)]
    for extra in combinations(allowed,3):
        if any(slope(a,b) not in mask for a,b in combinations(extra,2)):continue
        sites = tri+extra
        if any(len({line_value(q,s) for q in five})==1
               for five in combinations(sites,5) for s in (slope(five[0],five[1]),)):
            continue
        yield sites

def rebuild_signatures():
    # For each target mask transport all normalized triangles to it by PGL.
    # Projective transformations here act on slopes via GL of the affine plane.
    data={tuple(mask):set() for mask in SIX_MASKS}
    for a,b,c,d in product(range(P),repeat=4):
        if not (a*d-b*c)%P or next(k for k in (a,b,c,d) if k)!=1:continue
        pts=[(a+s*b,c+s*d) for s in range(P)]+[(b,d)]
        perm=[y*pow(x,-1,P)%P if x%P else P for x,y in pts]
        for target in SIX_MASKS:
            source=tuple(i for i in range(14) if perm[i] in target)
            if not {0,12,13}<=set(source):continue
            src_axes=sorted(all_slopes-set(source))
            order=[src_axes.index(perm.index(j)) for j in sorted(all_slopes-set(target))]
            for row in triangle_rows(source):
                data[target].add(tuple(row[i] for i in order))
    return data

@cache
def triangle_rows(source):
    axes=sorted(all_slopes-set(source))
    return {tuple(label(tuple(sorted(line_value(q,s) for q in sites))) for s in axes)
            for sites in normalized_sets(set(source))}

def tables():
    families=set()
    words=set()
    for bad in BAD_MASKS:
        for grid in audit(bad,13,True):
            sites=[q for q,occupied in zip(plane,grid) if occupied]
            for s in range(14):
                rows=[sorted(q[1] if s==P else q[0] for q in sites if line_value(q,s)==t)
                      for t in range(P)]
                if len(bad)==4 and all(len(r)==6 for r in rows):
                    labels=[label(tuple(r)) for r in rows]
                    for a,b in product(range(1,P),range(P)):
                        words.add(tuple(labels[(a*t+b)%P] for t in range(P)))
                if max(map(len,rows))<11:continue
                z=next(i for i,r in enumerate(rows) if not r)
                for u,r in enumerate(rows):
                    if len(r)!=4:continue
                    permuted=[rows[(z+(u-z)*t)%P] for t in range(P)]
                    centered=[[ (x-sum(v)*pow(len(v),-1,P))%P for x in v] for v in permuted]
                    families.add(min(tuple(tuple(sorted(a*x%P for x in v)) for v in centered)
                                     for a in range(1,P)))
    return families,words

def transversal(sites,a,b):
    # Choose coordinate triples subject to all three projections being bijections.
    # For a four-site slice explicitly exclude every collinear selection.
    def extend(i,ys,zs,chosen):
        if i==len(sites):
            return len(sites)!=4 or len({slope(chosen[0],q) for q in chosen[1:]})>1
        x=sites[i]
        for y in ys:
            z=(a*x+b*y)%P
            if z in zs and extend(i+1,ys-{y},zs-{z},chosen+[(x,y)]):
                return True
        return False
    return extend(0,set(sites),set(sites),[])

if __name__=='__main__':
    observed=rebuild_signatures()
    for mask,rows in observed.items():
        assert rows==set(signatures(mask)),mask
    families,words=tables()
    assert len(words)==260 and words==set(sequences())
    assert len(families)==2 and families==set(rich_families())
    for family in families:
        assert not any(all(transversal(v,a,b) for v in family if 2<=len(v)<=4)
                       for a,b in product(range(1,P),repeat=2))
    print('Triangle normalization reproduces all five signature tables.',
          'Independent grids reproduce the 260 words and both three-view contradictions.')
