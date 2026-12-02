"""Replay size-2p descent. Python 3.9+, C++17; no third-party packages."""
import argparse
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from subprocess import run
from time import monotonic
from chords import coherent_cap
from projections import cap_exists, masks, profile_list, projection, translated

HERE=Path(__file__).resolve().parent
SCRATCH=HERE.parents[1]/'.scratch'/HERE.name
SCRATCH.mkdir(parents=True,exist_ok=True)
masks_of_size=lru_cache(None)(lambda p,k:tuple(masks(p,k)))
has_cap=lru_cache(None)(cap_exists)


def check(p,log):
    # p-1 uniform directions imply two layers, excluded on paper.
    # Any slice of size p would supply at least p uniform directions.
    height=p-1
    max_degree=max(1,p-6)
    path=SCRATCH/f'profiles-{p}.txt'
    with path.open('w') as out:
        run([SCRATCH/'profiles',str(p),str(max_degree)],stdout=out,check=True)
    @lru_cache(None)
    def feasible(mask,h):
        assert p-1-len(mask)<=max_degree
        f=projection(p,mask,h,path)
        if f is not None:
            # Verify the reconstructed multiset directly in primal coordinates.
            assert sum(f)==2*p and max(f)<=2 and min(f)>=0
            actual=[]
            for s in range(p+1):
                g=[0]*p
                for i,w in enumerate(f):
                    x,y=divmod(i,p)
                    g[x if s==p else (y-s*x)%p]+=w
                assert max(g)<=h
                if min(g)==max(g):actual.append(s)
            assert tuple(actual)==mask
        return f is not None

    def rule_out(n):
        # Each slope is a matching on a cap of n points.
        lower=(n*(n-1)//2+n//2-1)//(n//2)
        for k in range(lower,p-1):
            for mask in masks_of_size(p,k):
                if not has_cap(p,mask,n):
                    print('CAP',p,n,mask,file=log,flush=True)
                    continue
                if feasible(mask,height):return False
                print('PROFILE',p,height,mask,file=log,flush=True)
        return True

    for n in range(min(height,7),3,-1):
        assert rule_out(n), (p,n,height)
        height=n-1
        print(f'p={p} plane height <= {height}',flush=True)
        if height<=4:break
    if height<=3:
        assert (p+1)*height<4*p
        return
    for k in range(5,p-1):
        for mask in masks_of_size(p,k):
            assert not feasible(mask,height), (p,k,mask)
            print('PROFILE',p,height,mask,file=log,flush=True)
    cap=coherent_cap(p)
    max_dirs=1+3*(p+1)
    pairs=p*(2*p-1)
    assert pairs>len(cap)*max_dirs
    print(f'p={p} coherent cap {len(cap)}, pairs {pairs} > {len(cap)} * {max_dirs}',flush=True)


def compare_catalogues(p):
    """Compare the complete monomial and line-sample domains used by the certificates."""
    manifest=HERE/'certificates'/f'manifest-{p}.txt'
    shapes=set()
    for entry in manifest.read_text().splitlines():
        _,kind,h,mask=entry.split()[0].split('-')
        if kind=='profile':
            shapes.add((p-1-bin(int(mask)).count('1'),int(h)))
    source=SCRATCH/f'profiles-{p}.txt'
    for degree,height in sorted(shapes):
        centered=profile_list(p,degree,height,source)
        expected={translated(c,t,p)+(0,)*(degree+1-len(c))
                  for c in centered for t in range(p)}
        samples=run([SCRATCH/'sample_profiles',str(p),str(degree),str(height)],
                    check=True,capture_output=True,text=True).stdout
        rows=[tuple(map(int,line.split())) for line in samples.splitlines()]
        assert len(rows)==len(expected) and set(rows)==expected,(p,degree,height)
    return len(shapes)


def control_profiles():
    # Independently check a feasible eight-slope relaxation by its line sums.
    # Each pair gives the two y-coordinates above consecutive x-coordinates.
    ys = [(0,0),(10,11),(1,8),(8,12),(6,9),(3,11),(7,9),
          (4,6),(2,10),(4,7),(1,5),(5,12),(2,3)]
    uniform = [13]  # vertical by construction
    for slope in range(13):
        masses = [0]*13
        for x, pair in enumerate(ys):
            for y in pair:
                masses[(y-slope*x)%13] += 1
        assert max(masses) <= 6
        if min(masses)==2:
            uniform.append(slope)
    assert sorted(uniform)==[0,1,2,3,5,6,9,13]
    mask=tuple(sorted(uniform))
    assert not has_cap(13,mask,6)
    path=SCRATCH/'positive-quartics.txt'
    with path.open('w') as out:
        run([SCRATCH/'profiles','13','4'],check=True,stdout=out)
    assert projection(13,mask,6,path) is not None

    # Exhaust all reduced nonconstant polynomials at 5; go through degree
    # four at 7. Check the deficit bound also for integer means other than two.
    for p, top in [(5,4),(7,4)]:
        for degree in range(1,top+1):
            for c in product(range(p),repeat=degree+1):
                if c[-1]==0:
                    continue
                g=[sum(a*pow(t,i,p) for i,a in enumerate(c))%p for t in range(p)]
                k, rem=divmod(sum(g),p)
                if rem==0:
                    deficit=sum(max(0,k-v) for v in g)
                    assert p-1-degree <= deficit <= degree*k*(k+1)//2


def check_explicit_bounds():
    # A seven-point cap with just seven directions, unlike the p=11 control.
    heptagon=[(1,0),(4,12),(5,5),(10,2),(10,11),(5,8),(4,1)]
    def slope(a,b):
        dx=(b[0]-a[0])%13
        return (b[1]-a[1])*pow(dx,-1,13)%13 if dx else 13
    for a in heptagon:
        assert len({slope(a,b) for b in heptagon if b!=a})==6
    assert {slope(a,b) for a,b in combinations(heptagon,2)}=={2,4,6,7,9,11,13}

    cap=[(0,0),(1,0),(0,1),(1,1),(2,4),(2,5),(3,5)]
    for a,b,c in combinations(cap,3):
        dx,dy=b[0]-a[0],b[1]-a[1]
        assert (dx*(c[1]-a[1])-dy*(c[0]-a[0]))%13
    for (a,b),(c,d) in combinations(combinations(cap,2),2):
        u=tuple((y-x)%13 for x,y in zip(a,b))
        v=tuple((y-x)%13 for x,y in zip(c,d))
        if (u[0]*v[1]-u[1]*v[0])%13==0:
            assert u==v or u==tuple(-x%13 for x in v)

    # Self-conjugate prime obstruction to the order of a Butson matrix.
    def excluded(p,n):
        for q in range(2,n+1):
            if q==p or n%q or any(q%d==0 for d in range(2,q)):
                continue
            v,remainder=0,n
            while remainder%q==0:
                v+=1
                remainder//=q
            if n*v%2 and any(pow(q,t,p)==p-1 for t in range(1,p)):
                return True
        return False
    assert [13*m for m in range(2,10) if excluded(13,13*m)]==[65,91]
    assert excluded(5,15) and excluded(7,21) and excluded(11,77)


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled (omit -O and -OO).")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--audit-domains',action='store_true',
                        help='compare full coefficient and sample catalogues in the manifests')
    parser.add_argument('primes',type=int,nargs='*',default=[5,11,13],choices=None)
    args=parser.parse_args()
    start=monotonic()
    run(['c++','-std=c++17','-O3',HERE/'profiles.cpp','-o',SCRATCH/'profiles'],check=True)
    if args.audit_domains:
        run(['c++','-std=c++17','-O3',HERE/'sample_profiles.cpp','-o',SCRATCH/'sample_profiles'],check=True)
    for p in args.primes:
        if p not in (5,11,13):raise SystemExit('packaged proof supports 5, 11, 13')
        with (SCRATCH/f'checks-{p}.txt').open('w') as log:check(p,log)
        if args.audit_domains:
            print(f'p={p} matched {compare_catalogues(p)} complete profile catalogues.',flush=True)
    control_profiles()
    check_explicit_bounds()
    print(f'Passed in {monotonic()-start:.1f} seconds.')

if __name__=='__main__':main()
