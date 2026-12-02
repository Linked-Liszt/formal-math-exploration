"""Inject translated polynomial catalogs into the production profile recursion at m=1.

The full degree-eleven catalog would cost 13**12 before joining. Restrict the
control *input* to profiles of three marked grids, with all translations, and
retain the polynomial, integer inversion, fiber, and symmetry tests.
"""
from collections import Counter
from itertools import product, permutations
from pathlib import Path
D=Path(__file__).resolve().parents[1]
F=range(13)
def production_rows(rows):
    pts={(x,t) for t,r in enumerate(rows) for x in r}
    seeds=[pts]
    for u,v in [(2,8),(3,9)]:
        seeds.append((pts-{(u,0),(v,1)})|{(u,1),(v,0)})
    pools=[]
    for s in F:
        pool=set()
        for Q in seeds:
            profile=Counter((y-s*x)%13 for x,y in Q)
            if max(profile.values())==1:continue
            for k in F:
                g=tuple(profile[(i+k)%13] for i in F)
                c=(g[0],)+tuple(-sum(g[t]*pow(t,12-j,13) for t in F)%13 for j in range(1,12))
                assert all(sum(a*pow(t,j,13) for j,a in enumerate(c))%13==g[t] for t in F)
                d=max(j for j,a in enumerate(c) if a)
                pool.add((c,g,c[d-1]==0))
        pools.append(sorted(pool))
    code=(D/'census52.py').read_text()
    def edit(old,new,n=1):
        nonlocal code
        assert code.count(old)==n,old
        code=code.replace(old,new)
    edit('4*(L-1)','1*(L-1)',3)
    edit('not in (0,13,26,39,52)','not in (0,13)')
    edit('rows=catalog(L-2)','rows=[]')
    edit('[centered,centered]+[rows]*(L-2)','[[r for r in pool if i>=2 or r[2]] for i,pool in enumerate(pools)]')
    ns={'__name__':'adapted_census','pools':pools}
    exec(compile(code,'adapted_census.py','exec'),ns)
    counts,actual=ns['census']((13,),collect=True)
    key=ns['translation_key']
    target=key(bytes(int(q in pts) for q in product(F,repeat=2)))
    assert target in {key(g) for g in actual}
    # Restore the complete linear orbit of the planted input, then use the
    # actual affine partitioner. Only the control input catalogs were restricted.
    orbit={key(bytes(target[k] for k in perm)) for perm in ns['linear_maps']((13,))}
    rep,=ns['affine_classes']((13,),orbit)
    h=bytes.fromhex(rep['grid']);best=None
    for s in F:
        rs=[tuple(x for x in F if h[13*x+(s*x+t)%13]) for t in F]
        if sorted(map(len,rs))!=[0]*10+[1,6,6]:continue
        for a,b in permutations([t for t,r in enumerate(rs) if len(r)==6]):
            c=(2*b-a)%13
            if len(rs[c])!=1:continue
            for u,v in product(range(1,13),F):
                k=tuple(tuple(sorted((u*x+v)%13 for x in rs[i])) for i in (a,b,c))
                if best is None or k<best:best=k
    assert best==tuple(rows[:3])
    print('production coefficient filter at adjusted mass',counts,len(orbit),flush=True)
    return list(best)+[()] * 10
if __name__=='__main__':
    from controls import chart,positive13
    positive13(production_rows(chart(13)))
