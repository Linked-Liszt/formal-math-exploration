"""Recover a planted mass-one quotient before trying the production lift masks."""
from functools import cache
from itertools import combinations, permutations, product
from unittest.mock import patch
from collections import Counter

from census52 import affine_classes, linear_maps, translation_key

P = 13
F = range(P)
GRID = list(product(F, repeat=2))


def catalogue(sites):
    """All translates of each nonconstant profile, with its polynomial and centering flag."""
    pool={}
    for slope in F:
        counts=Counter((y-slope*x)%P for x,y in sites)
        for offset in F:
            row=tuple(counts[(x+offset)%P] for x in F)
            coeff=(row[0],)+tuple(-sum(row[x]*pow(x,12-j,P) for x in F)%P
                                  for j in range(1,12))
            degree=max(j for j,c in enumerate(coeff) if c)
            assert degree>0 and sum(row)==len(sites)
            assert all(sum(a*pow(x,i,P) for i,a in enumerate(coeff))%P==row[x] for x in F)
            pool[coeff]=(coeff,row,coeff[degree-1]==0)
    return list(pool.values())


def recover_marked_graph(sites):
    # The terminal census has fixed mass 52. Four disjoint vertical translates
    # give a reversible input of exactly that mass. After discovery each column
    # has a unique starting point for its four-term progression with step 3.
    import census52
    padding=tuple(3*i for i in range(4))
    packed={(x,(y+d)%P) for x,y in sites for d in padding}
    rows=catalogue(packed)
    assert len(packed)==52 and all(max(row)<=10 for _,row,_ in rows)
    target=translation_key(bytes(int(q in packed) for q in GRID))
    with patch.object(census52,'catalog',return_value=rows):
        _,grids=census52.census((P,),collect=True)
    grid=next((g for g in grids if translation_key(g)==target),None)
    if grid is None:
        raise ValueError('planted mass-52 quotient missing from terminal census')
    marked=set()
    for x in F:
        column={y for y in F if grid[P*x+y]}
        start,=(y for y in F if {(y+d)%P for d in padding}==column)
        marked.add((x,start))
    return marked


@cache
def planted_rows(shift=0):
    # Adapted from crosscheck/planted_census.py. Both production projection
    # searches retain their coefficient, inversion, fiber and centering filters.
    # Only the common input catalogue is restricted (full degree eleven would
    # require 13**12 coefficient tuples).
    from height8 import compatible_rows, sections, values
    import profiles

    seed={((x+shift)%P,t) for t,xs in enumerate((range(6),range(6,12),[12])) for x in xs}
    sites=recover_marked_graph(seed)
    good=(P,)
    polynomials=[c for c,_,centered in catalogue(sites) if centered]
    target = translation_key(bytes(int(q in sites) for q in GRID))
    with patch.object(profiles,'catalog',return_value=polynomials):
        for chosen in compatible_rows(good,12,1):
            grid = bytes((sum(values(c)[(y-s*x)%P] for s,c in enumerate(chosen))-12)//P
                         for x,y in GRID)
            if translation_key(grid)==target:
                break
        else:
            raise ValueError('planted quotient missing from projection census')
    orbit = {translation_key(bytes(grid[k] for k in perm)) for perm in linear_maps(good)}
    rep, = affine_classes(good,orbit)
    canonical = bytes.fromhex(rep['grid'])
    charts = []
    for slope in F:
        rows = dict(sections(canonical,slope))
        if sorted(map(len,rows.values())) != [0]*10+[1,6,6]:
            continue
        for a,b in permutations(t for t,r in rows.items() if len(r)==6):
            c=(2*b-a)%P
            if len(rows[c])==1:
                for u,v in product(range(1,P),F):
                    charts.append(tuple(tuple(sorted((u*x+v)%P for x in rows[t])) for t in (a,b,c)))
    return min(charts)+((),)*10


def candidates(rows):
    from instances52 import cases
    # Read the actual canonical slope representatives from the first chart.
    from itertools import islice
    body=''.join(' '.join(map(str,(len(r),*r)))+'\n' for r in rows)
    for _,_,instance in islice(cases(),7):
        mask=int(instance.splitlines()[0])
        yield mask,str(mask)+'\n'+body
