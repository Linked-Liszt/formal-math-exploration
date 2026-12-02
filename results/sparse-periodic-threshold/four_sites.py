"""All-period four-site tests. Edges carry folded-lag labels. See PROOF.md."""
from functools import cache
from itertools import combinations, permutations, product
from random import Random
from pathlib import Path
OLD=Path(__file__).resolve().parents[1]/"sparse-periodic-phase-retrieval"


def legacy():
    import importlib.util
    spec=importlib.util.spec_from_file_location('periodic_rank',OLD/'verify.py')
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


alg=legacy()
edges=tuple(combinations(range(4),2))
motions=[tuple(edges.index(tuple(sorted((p[i],p[j])))) for i,j in edges)
         for p in permutations(range(4))]


def canon(a):
    return min(tuple(a[i] for i in p) for p in motions)


def unlabelled(a):
    def relabel(b):
        v={}
        return tuple(v.setdefault(c,len(v)) for c in b)
    return min(relabel(tuple(a[i] for i in p)) for p in motions)


@cache
def forms(a):
    return [[(i,i) for i in range(4)]]+[
        [e for e,label in zip(edges,a) if label==h] for h in range(max(a)+1)]


@cache
def test(a,b,p):
    alg.P=p
    k=4
    rng=Random(13321+sum((e+1)*7**j for j,e in enumerate(a)))
    x=[rng.randrange(1,p) for j in range(k)]
    A,B=forms(a),forms(b)
    jac=alg.jac(A,x)
    assert not alg.null(jac,k)
    assert alg.value(A,x)[0]
    normals=alg.null(zip(*jac),len(A))
    eq=[]
    for normal in normals:
        H=[[0]*k for _ in range(k)]
        for h,bin_ in zip(normal,B):
            for i,j in bin_:
                H[i][j]+=h
                H[j][i]+=h
        eq.extend(H)
    U=alg.null(eq,k)
    c=sum(tuple(a[i] for i in m)==a for m in motions) if a==b else 0
    return alg.projective_bound(B,U,alg.value(A,x),c)


def census(p):
    report=[]
    for r in (4,5,6):
        shapes={canon(a) for a in permutations(range(6))} if r==6 else {
            canon(a) for a in product(range(r),repeat=6) if len(set(a))==r}
        sources={canon(unlabelled(a)) for a in shapes}
        pairs=0
        failed=[]
        for a in sorted(sources):
            for b in sorted(shapes):
                pairs+=1
                if not test(a,b,p) and not (a!=b and test(b,a,p)):
                    failed.append((a,b))
        print('prime',p,'lags',r,'sources',len(sources),'tests',pairs,'unresolved',len(failed),flush=True)
        report+=failed
    return report


def forced_diameters(a):
    """Two different bisectors of a chord in a circle are antipodal."""
    def label(i,j):
        return a[edges.index(tuple(sorted((i,j))))]
    forced=set()
    for i,j in edges:
        u,v=sorted(set(range(4))-{i,j})
        if label(i,u)==label(i,v) and label(j,u)==label(j,v):
            forced.add(label(i,j))
    return forced


if __name__=='__main__':
    failed=census(65537)
    assert failed==census(1000003)
    for a,b in failed:
        print('unresolved',a,b)
    assert all(len(forced_diameters(a)|forced_diameters(b))>1 for a,b in failed)
    print('Every residual real pair requires distinct half-period labels.')
