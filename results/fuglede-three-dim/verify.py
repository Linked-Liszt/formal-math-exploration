"""Exact finite checks. Run with unoptimized standard-library Python."""
from collections import Counter
from itertools import combinations, product
from math import comb
from slices import search


def check_orbits(n):
    p=31
    g=next(a for a in range(2,p) if pow(a,n,p)==1 and all(pow(a,i,p)!=1 for i in range(1,n)))
    if n==5:
        r, order = g, 5
        seeds=[(1,3),(1,8),(1,22),(5,9),(5,15),(5,16),(5,17),(5,28),
               (7,4),(7,11),(7,19),(7,29)]
    else:
        r, order = g*g%p, 3
        seeds=[(1,13),(1,20),(1,23),(2,3),(2,6),(3,14),(3,22),(4,6),
               (6,3),(6,7),(6,22),(8,21),(8,25),(11,26),(12,15),(12,30),
               (16,9),(16,23),(17,1),(17,12)]
    pts=[(0,0)]*2+[(x*pow(r,i,p)%p,y*pow(r,-i,p)%p) for x,y in seeds for i in range(order)]
    cap=[(pow(g,i,p),pow(g,-i,p)) for i in range(n)]
    assert len(set(pts))==61 and len(pts)==62
    good,slopes=set(),set()
    height=0
    for s in range(p+1):
        def entries(points):
            return Counter(x if s==p else (y-s*x)%p for x,y in points)
        c=entries(pts)
        height=max(height,max(c.values()))
        if len(c)==p and max(c.values())==2: good.add(s)
        a=entries(cap)
        assert max(a.values())<=2
        if len(a)<n: slopes.add(s)
    assert len(slopes)==n and slopes<=good and height<=n
    print(f'31-prime {n}-cap, slopes {sorted(slopes)}, uniform {sorted(good)}, height {height}')


def check_boolean_six():
    G={1,5,6,25,26,30}
    f={(0,0),(0,1)}|{(2*g%31,y) for g in G for y in (2,5,27,30)}|\
      {(4*g%31,y) for g in G for y in (3,9,15,17,23,29)}
    assert len(f)==62
    profiles=[Counter(x if s==31 else (y-s*x)%31 for x,y in f) for s in range(32)]
    assert {s for s,c in enumerate(profiles) if max(c.values())==2}==G
    assert max(max(c.values()) for c in profiles)==6


def check_high_projections():
    from census import classify, translate_key
    from profiles import masks, compatible_rows
    from lifts import quotient, GRID
    q=quotient()
    expected=translate_key(bytes(int((2*x%13,2*y%13) in q) for x,y in GRID))
    for mask in masks(13,8):
        record=classify(mask,9)
        if mask==(0,1,2,3,4,5,6,13):
            assert record['count']==12 and len(record['affine_classes'])==1
            assert bytes.fromhex(record['affine_classes'][0]['grid'])==expected
        else:
            assert record['count']==0
    for mask in masks(13,7):
        assert next(compatible_rows(mask,7),None) is None


def centered_profiles(dmax,m):
    rows=[]
    for d in range(1,dmax+1):
        for c in product(range(13),repeat=d):
            if c[-1]==0: continue
            coeff=c[:-1]+(0,c[-1])
            vals=[sum(a*x**i for i,a in enumerate(coeff))%13 for x in range(13)]
            delta=m*13-sum(vals)
            if 0<=delta<=13*vals.count(0) and delta%13==0:
                rows.append(coeff)
    return set(rows)


def check_39_grid():
    # Profiles for bad slopes 7..12, in order of ascending monomial degree.
    coeffs=[(7,0,0,0,11),(5,0,12,0,10),(3,0,5,0,6),
            (3,0,4,0,7),(7,0,7,0,3),(3,0,11,0,2)]
    grid=[]
    for x,y in product(range(13),repeat=2):
        mass=sum(sum(a*pow(y-s*x,i,13) for i,a in enumerate(c))%13
                 for s,c in zip(range(7,13),coeffs))-15
        assert mass in (0,13)
        if mass: grid.append((x,y))
    assert len(grid)==39
    original=[(0,0),(0,1),(1,0),(0,12),(1,2),(1,4),(12,0),(12,9),(12,11)]
    nine=[(x,(y+x)%13) for x,y in original]
    for s in range(14):
        def counts(pts):
            return Counter(x if s==13 else (y-s*x)%13 for x,y in pts)
        profile=counts(grid)
        good=max(profile.values())==3
        assert good==(s<7 or s==13)
        assert max(profile.values())<=8
        sliced=counts(nine)
        assert max(sliced.values())<=3 and (good or len(sliced)==9)


if __name__=='__main__':
    if not __debug__: raise SystemExit('omit -O')
    check_orbits(5)
    check_orbits(6)
    check_boolean_six()
    assert centered_profiles(3,3)==({(3,0,0,a) for a in (2,3,10,11)}|
                                     {(9,0,0,a) for a in (4,6,7,9)})
    squares={t*t%13 for t in range(1,13)}
    assert centered_profiles(2,4)=={(4 if a in squares else 8,0,a) for a in range(1,13)}
    assert all((15+6*k-12)%13 for k in range(6))
    assert all((16+4*k-12)%13 for k in range(5))
    for k,n,h in [(5,8,5),(7,8,3),(8,10,3),(5,7,3),(4,6,6),(9,11,4)]:
        assert search(k,n,h) is None, (k,n,h)
    for N in range(184):
        assert N*N-239*N+14640>150 and N*N-99*N+2745>75
        assert N*N-169*N+7320>0  # (n-5)(n-8), 13-14*13=-169
    for m in (8,9):
        for a in range(14):
            if 13*m+13*a<=6*m+8*13: assert a<=3
    assert sum((z-6)**2 for z in range(13))//26==7
    assert 14*comb(78,2)-183*13*comb(6,2)==13*489 and 489%7!=0
    check_39_grid()
    from triples import check as check_triples
    from lifts import check as check_lifts
    check_triples()
    check_high_projections()
    check_lifts()
    print('All finite checks passed.')
