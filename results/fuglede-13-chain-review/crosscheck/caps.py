"""One-sided geometric checks for all archived cap tasks. The coherent cap
test allows every direction including vertical (no missing-direction assumption)."""
from pathlib import Path
from itertools import combinations,product
from functools import cache
from collections import Counter
F=range(13)
P=list(product(F,repeat=2))
@cache
def info(i,j):
    dx=(P[i][0]-P[j][0])%13
    dy=(P[i][1]-P[j][1])%13
    return (dy*pow(dx,-1,13)%13 if dx else 13),min(dx or dy,13-(dx or dy))
def coherent():
    seven=set()
    counts=Counter()
    def visit(X,pool,used):
        counts[len(X)]+=1
        if len(X)==7:seven.add(tuple(sorted(X)))
        assert len(X)<8
        for k,z in enumerate(pool):
            updated=dict(used)
            seen=set()
            for x in X:
                s,g=info(x,z)
                if s in seen or updated.get(s,g)!=g:break
                seen.add(s)
                updated[s]=g
            else:visit(X+(z,),pool[k+1:],updated)
    tri=(0,1,13)
    visit(tri,[z for z in range(169) if z not in tri],dict(info(i,j) for i,j in combinations(tri,2)))
    print('coherent triangle counts',counts,flush=True)
    model=[(0,0),(1,0),(0,1),(1,1),(2,4),(2,5),(3,5)]
    from itertools import permutations
    orbit=set()
    for a,b,c in permutations(model,3):
        det=(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
        inv=pow(det,-1,13)
        def idx(pt):
            x,y=pt[0]-a[0],pt[1]-a[1]
            return 13*((inv*(x*(c[1]-a[1])-y*(c[0]-a[0])))%13)+((inv*((b[0]-a[0])*y-(b[1]-a[1])*x))%13)
        orbit.add(tuple(sorted(map(idx,model))))
    assert seven==orbit and len(orbit)==210
def masked(n,M):
    s=next(i for i in F if i not in M)
    # Missing slope s vertical, as for the six-set signature generator.
    L={0 if r==13 else pow((r-s)%13,-1,13) for r in M}
    todo=set(combinations(F,n))
    while todo:
        X=min(todo)
        todo.difference_update(tuple(sorted((a*x+b)%13 for x in X)) for a,b in product(F[1:],F))
        def dfs(Y):
            i=len(Y)
            assert i<n
            for r in L:
                y=r*(X[i]-X[0])%13
                slopes={(y-v)*pow((X[i]-X[j])%13,-1,13)%13 for j,v in enumerate(Y)}
                if len(slopes)==i and slopes<=L:dfs(Y+(y,))
        dfs((0,))
def main():
    D=Path(__file__).resolve().parents[2]/'fuglede-finite-groups/certificates'
    for line in (D/'manifest-13.txt').read_text().splitlines():
        name=line.split()[0]
        _,kind,n,b=name.split('-')
        if kind=='cap':
            masked(int(n),[i for i in range(14) if int(b)>>i&1])
            print(name,flush=True)
    coherent()
if __name__=='__main__':main()
