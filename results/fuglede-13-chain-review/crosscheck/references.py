from itertools import combinations,product
from pathlib import Path
import random
import importlib.util
def load(path):
    spec=importlib.util.spec_from_file_location('tested',path)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod
def truth(p,A,B):
    if len(A)!=len(B):return False
    for u,v in combinations(B,2):
        vals=[sum(x*(i-j) for x,i,j in zip(a,u,v))%p for a in A]
        if len({vals.count(t) for t in range(p)})!=1:return False
    return True
def main():
    root=Path(__file__).resolve().parents[2]
    rng=random.Random(80239)
    for folder,script in [('fuglede-finite-groups','finite_grid'),('fuglede-three-dim','spectral'),('fuglede-52-78','spectral')]:
        m=load(root/folder/'reference'/(script+'.py'))
        def test(p,A,B):
            actual=m.is_spectrum(p,A,B) if script=='finite_grid' else m.analyze(p,len(A[0]),A,B)['spectral']
            assert actual==truth(p,A,B)
        for p in (3,5,7,13):
            A=[(x,x*x%p,x**3%p) for x in range(p)]
            B=[(x,0,0) for x in range(p)]
            test(p,A,B)
            # Translate by a nonzero frequency and apply contragredient shear.
            test(p,[(x,(y+2*x)%p,z) for x,y,z in A],[((x-2*y)%p,(y+4)%p,z) for x,y,z in B])
            test(p,A,B[:-1])
            for _ in range(15):
                test(p,A,rng.sample(list(product(range(p),repeat=3)),p))
            try:test(p,A,[*B[:-1],(p,0,0)])
            except ValueError:pass
            else:raise AssertionError('duplicate accepted')
        p=13
        A=[(t*t,t,t,-1) for t in range(p)]+[(2*t*t,2*t,t,-2) for t in range(p)]
        B=[(0,2*t,0,t*t) for t in range(p)]+[(1,0,-4*t,2*t*t) for t in range(p)]
        test(p,A,B)
        test(p,A,[(0,1,1,1)]+B[1:])
        if script=='finite_grid':
            assert m.find_tiling_complement(13,A) is None
        # Every 3-subset of the 3x3 plane: compare discovery to all triples of frequencies.
        grid=list(product(range(3),repeat=2))
        for A in combinations(grid,3):
            b=m.find_spectrum(3,A) if script=='finite_grid' else m.analyze(3,2,A)['candidate_spectrum']
            assert (b is not None)==any(truth(3,A,B) for B in combinations(grid,3))
            if b is not None:assert truth(3,A,b)
        print(folder,'passed',flush=True)
    # Check outputs of height basis directly, after permuting the site order.
    mod=load(root/'fuglede-52-78/reference/height_system.py')
    import json
    for file in (root/'fuglede-52-78/census').glob('*.json'):
        for rec in json.loads(file.read_text())['affine_classes']:
            if rec['fiber']>1:continue
            X=[divmod(i,13) for i,n in enumerate(bytes.fromhex(rec['grid'])) if n]
            rng.shuffle(X)
            anchors,V=mod.basis(X)
            assert len(V)==21
            zero=[0]*52
            assert mod.first_failed_moment(X,zero) is None
            zero[0]=1
            assert mod.first_failed_moment(X,zero) is not None
            for w in V:
                assert all(w[i]==0 for i in anchors)
                assert all(sum((x**i)*(y**j)*h for (x,y),h in zip(X,w))%13==0 for i in range(7) for j in range(7-i))
if __name__=='__main__':main()
