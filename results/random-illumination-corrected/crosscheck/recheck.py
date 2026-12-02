"""Independent exact checks. Run with the project's Python. Well under 1 GB."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from reference.illumination import partner, phase_unique, placement_probability, sector_unique
from reference.joint import failure_probability


def grid(shape):
    return list(product(*(range(n) for n in shape)))


def anchor_check(shape, support):
    # Mask angle sqrt(2)*9**i, object angles rational, allowed set Q/Z.
    # After a common rotation, simultaneous rationality is exactly equality
    # of the irrational coefficients. Base 9 separates every difference of
    # two mask rows, whose entries have magnitude <= 4.
    box = grid(shape)
    weight = {p: 9**i for i, p in enumerate(box)}
    support = set(support)
    models = []
    for sign in (-1, 1):
        shifts = product(*(range(-n, 2*n) for n in shape))
        for t in shifts:
            if sign == 1 and not any(t):
                continue
            candidate = {}
            for p in support:
                x = tuple(a+sign*b for a,b in zip(t,p))
                if x not in weight:
                    break
                candidate[x] = sign*weight[p]-weight[x]
            else:
                models.append(candidate)
    counts = Counter()
    for k in (2, 3):
        for sites in combinations(sorted(support), k):
            for exact in (True, False):
                hits = [m for m in models if (not exact or m.keys()==support)
                        and all(p in m for p in sites) and len({m[p] for p in sites})==1]
                fits = False
                if k == 2:
                    p,q = sites
                    image = {tuple(a+b-c for a,b,c in zip(p,q,x)) for x in support}
                    fits = image == support if exact else image <= weight.keys()
                assert len(hits) == int(fits)
                assert phase_unique(shape,support,sites,exact) == (not hits)
                counts[k, bool(hits)] += 1
    return counts


def lag_terms(obj,mask):
    # Formal phasor multiset per lag with rational weights. Equality suffices.
    acc = Counter()
    for x,(a,u) in obj.items():
        for y,(b,v) in obj.items():
            lag = tuple(i-j for i,j in zip(x,y))
            phase = (u+mask[x][1]-v-mask[y][1])%1
            acc[lag,phase] += a*b*mask[x][0]*mask[y][0]
    return acc


def constructors():
    shape=(3,4)
    box=grid(shape)
    obj={p:(1,Q(j,19)) for j,p in enumerate(box) if j not in (2,4,6)}
    mask={p:(1+(j%3),Q(3**j,1000003)) for j,p in enumerate(box)}
    p,q=(1,1),(1,2)
    # Occupy both interior anchors, but keep a noncentrally symmetric hole.
    obj[q]=1,Q(11,19)
    sites=(p,q)
    allowed={x:[obj[x][1],Q(2,7),Q(5,11)] for x in sites}
    g=partner(shape,obj,mask,sites,allowed=allowed)
    assert g and g.keys()!=obj.keys()
    assert all(g[x][1] in allowed[x] for x in sites)
    assert lag_terms(g,mask)==lag_terms(obj,mask)
    broken=g.copy()
    broken[p]=(2*g[p][0],g[p][1])
    assert lag_terms(broken,mask)!=lag_terms(obj,mask)
    assert partner(shape,obj,mask,sites,allowed=allowed,exact_support=True) is None
    # A partial factor flip which no placement can produce under the prior.
    box=grid((2,3))
    obj={p:((1,2)[p[0]]*(1,1,3)[p[1]],(0,Q(1,4),0)[p[1]]) for p in box}
    mask={p:(1,0) for p in box}
    flip={p:obj[1-p[0],p[1]] for p in box}
    sites=((0,0),(0,1),(1,0))
    assert all(flip[x][1]==obj[x][1] for x in sites)
    assert lag_terms(flip,mask)==lag_terms(obj,mask)
    assert partner((2,3),obj,mask,sites) is None
    assert phase_unique((2,3),obj,sites)
    # Stronger quantifier control: pick the objects AFTER a known phase mask.
    # Solve the three prescribed phases on an L-shaped triple by row+column phases.
    mask={p:(1,Q(7**j,1009)) for j,p in enumerate(box)}
    target=(Q(1,9),Q(2,9),Q(4,9))
    a,b,c=[v+mask[x][1] for x,v in zip(sites,target)]
    row_phase=(0,c-a)
    col_phase=(a,b,Q(1,11))
    obj={}
    for i,j in box:
        angle=(row_phase[i]+col_phase[j]-mask[i,j][1])%1
        obj[i,j]=(1,2)[i]*(1,1,3)[j],angle
    flip={p:(r*(2 if p[0]==0 else Q(1,2)),v) for p,(r,v) in obj.items()}
    assert tuple(obj[p][1] for p in sites)==target
    assert all(flip[p][1]==obj[p][1] for p in box)
    assert lag_terms(obj,mask)==lag_terms(flip,mask)
    print("partial factor flips pass fixed triple phases at constant and nonconstant masks")


def volume(offsets,w,tight):
    # Relative group angles after fixing group 0. Integrate by the regular
    # periodic D-grid. A triangle in each 2-D grid square (an interval in 1-D)
    # suffices, since all moving endpoint-order lines have slopes 0,1,infinity.
    D=lcm(w.denominator,*(Q(x).denominator for pair in offsets for x in pair))
    k=len(offsets)
    hits=0
    for cell in product(range(D),repeat=k-1):
        for order in permutations(range(1,k)):
            shifts=[0]+[Q(k*c+j,k*D) for c,j in zip(cell,order)]
            a=sorted({(s-v)%1 for s,pair in zip(shifts,offsets) for v in pair})
            if tight:
                ok=any(all((x-y)%1<=w for x in a) and (y+w)%1 in a for y in a)
            else:
                gaps=[y-x for x,y in zip(a,a[1:]+[a[0]+1])]
                ok=max(gaps)>=1-w
            hits+=ok
    return Q(hits,D**(k-1)*factorial(k-1))


def sectors():
    cases=[((2,2),[[0,Q(1,8)],[0,0]],Q(1,8),Q(1,8),False),
           ((2,2),[[0,Q(1,8)],[0,0]],Q(1,8),Q(1,8),True),
           ((2,3),[[0,Q(1,12)],[0,Q(1,8)],[0,0]],Q(1,6),Q(7,288),False),
           ((2,3),[[0,0]]*3,Q(3,5),Q(24,25),False),
           ((2,3),[[0,Q(1,2)],[0,Q(1,2)],[0,0]],Q(1,2),Q(0),True)]
    for shape,pairs,w,want,tight in cases:
        box=grid(shape)
        f={}
        for i,(a,b) in enumerate(pairs):
            f[box[i]]=1,a
            f[box[-1-i]]=1,b
        assert volume(pairs,w,tight)==want
        assert failure_probability(shape,f,box,0,w,tight=tight)==want
        assert sector_unique(shape,f,box,0,w,tight=tight)==(want==0)
        print("sector",shape,w,tight,want)

    f={p:(1,0) for p in grid((2,2))}
    # A wrapped subarc common to all four masks. A sum of four iid unit
    # uniforms after reflecting the negative signs gives the Irwin-Hall CDF.
    arcs={p:(Q(7,8),Q(1,4)) for p in f}
    def cdf(x):
        return sum((-1)**j*comb(4,j)*max(0,x-j)**4 for j in range(5))/24
    exact=cdf(Q(5,2))-cdf(Q(3,2))
    assert exact==Q(115,192)==failure_probability((2,2),f,f,0,Q(1,8),mask_arcs=arcs)
    f={p:(1,0) for p in grid((2,3))}
    for sites,k in [(((0,2),(1,2)),2),(((0,1),(0,2)),3)]:
        assert failure_probability((2,4),f,sites,0,Q(1,5),require_nonzero=True)==1-Q(3,5)**k

    # A legal wide sector. Two singleton angles always fit in a semicircle.
    # CPython cannot materialize product's range pool past sys.maxsize.
    huge = Q(1,2) + Q(1,2**70)
    assert failure_probability((2,2),{p:(1,0) for p in grid((2,2))},
                               [(0,0),(0,1)],0,huge)==1
    try:
        placement_probability([[0],[0]],huge)
    except OverflowError as exc:
        print("valid wide rational placement_probability:",exc)
    else:
        assert placement_probability([[0],[0]],huge)==1

    # Malformed distribution: same absent entries can go unchecked or raise
    # KeyError depending on whether the early-accept branch is taken.
    f={p:(1,0) for p in grid((2,2))}
    assert failure_probability((2,2),f,[],0,0,mask_arcs={})==1
    try:
        failure_probability((2,2),f,f,0,Q(1,8),mask_arcs={})
    except KeyError as exc:
        print("incomplete mask_arcs KeyError",exc)
    else:
        raise AssertionError("expected missing law to be detected")


def uncertain():
    pts=grid((2,2))
    f=dict(zip(pts,[(a,0) for a in (1,3,4,2)]))
    g=dict(zip(pts,reversed(list(f.values()))))
    one={p:(1,0) for p in pts}
    assert lag_terms(f,one)==lag_terms(g,one)
    delta=Q(1,16)
    for u in [Q(1,64), Q(1,8)]:
        mask=dict(one)
        mask[pts[-1]]=1,u
        centers=[(mask[p][1]+mask[q][1]+delta/2)%1 for p,q in zip(pts,reversed(pts))]
        dist=(centers[0]-centers[1])%1
        fits=min(dist,1-dist)<=delta
        assert fits==(u<delta)
        if fits:
            theta=(centers[0]+centers[1])/2
            alt={p:(1,(theta-mask[q][1])%1) for p,q in zip(pts,reversed(pts))}
            for p in pts:
                distance=(alt[p][1]-mask[p][1]-delta/2)%1
                assert min(distance,1-distance)<=delta/2
            assert lag_terms(f,mask)==lag_terms(g,alt)
    assert Q(1,8)==2*delta > 4*(2*delta)**2
    assert Q(1,12)==4*delta/3 > 4*(2*delta)**2


if __name__=="__main__":
    totals=Counter()
    for shape,A in [
        ((3,3),set(grid((3,3)))-{(0,1),(1,2)}),
        ((3,4),set(grid((3,4)))-{(0,1),(2,2),(1,3)}),
        ((5,5),{(1,1),(3,1),(1,3),(3,3),(2,2),(2,3)}),
        ((3,4,3),{(0,0,0),(0,2,0),(1,1,1),(2,2,2),(1,0,2),(2,0,1)})]:
        totals.update(anchor_check(shape,A))
    print("anchor counts (number of anchors, ambiguity)",dict(sorted(totals.items())))
    constructors()
    sectors()
    uncertain()
    print("all independent assertions passed")
