# T5 source check and exact searches

## Statement and novelty

- So's Conjecture 7.3 asserts that different integral circulant symbols give different spectra at fixed order. The count of isomorphism classes follows afterward. I checked the publisher's indexed text of §7; the DOI redirect itself refused the web client. [So, *Integral circulant graphs*](https://doi.org/10.1016/j.disc.2005.11.006)
- Li and Liu's Theorem 1.2 includes squarefree three-prime orders. Theorem 1.3(a,b) requires each proper prefix product of the increasing odd prime powers to be smaller than the next prime, and permits one extra factor 2. Parts (c,d) are two-prime families. I checked the theorem text in the authors' full HTML. In particular their part (b) already handles \(2q r^c\) for odd primes \(q<r\). Together with T5's odd result this covers **all \(pq r^c\) with \(p<q<r\)**. [Li and Liu, §1](https://arxiv.org/html/2402.04067v1)
- Zhang studies additive relations on totient weights. Relevant prior results include conditional Theorems 5.1 and 5.5, fixed-row Proposition 5.4 and adjacent-row Lemma 5.3. The November 26 project notes already give the all-labels sufficient criterion on paper. Odd \(pq r^c\) is an application and formalization of that criterion. The selected-row and binary results below also deal with missing labels or missing signs. [Zhang, §§4–6](https://arxiv.org/html/2310.11545) · [Earlier project proof](NOTES.md)
- Jiang and Yang's September preprint treats \(p^a q\) with \(p<q\) in Theorem 1.1. Its §3 gives a layer identity and §4 reconstructs a smaller-order counting measure, including a special binary case. I searched the preprint identifier, citing works, “So's conjecture”, “integral spectral Adàm”, “integral circulant”, “three prime factors”, “cospectral”, and November 2026. No general three-prime result surfaced. [Jiang and Yang, §§1–4](https://arxiv.org/html/2609.20072v1)
- The external Lean search, local mathlib and project AI-lab catalogue turned up circulant matrices, graphs, energy and Hadamard problems. The public AI formalization on integral circulants concerns extremal energy. Publication priority of the T5 families has not been established. I checked statements rather than auditing the cited proofs. [Lean energy repository](https://github.com/Horace-Maxwell/ai4math-results) · Project catalogue

## Kernel scope

[So3.lean](So3.lean) duplicates the two original spectrum definitions verbatim. Its bridge groups the ordinary multiset on all frequencies by gcd, expands the three prime-power factors, and recovers the original proper divisor set. The seven printed theorems are in namespace `SoThree`.

| Theorem | Conclusion and hypotheses beyond distinct primes |
|---|---|
| `so_three_of_selected_rows` | Uniqueness for \(p^a q^b r^c\) given `LabelsOn` and `Separates` on specified base rows. |
| `so_three_of_labels` | Full identifiable base labels suffice for odd \(r\). |
| `so_three_separated_base` | Odd \(p,r\), with \(p^a<q-1\). All exponents arbitrary. |
| `so_odd_pq_prime_power` | \(pq r^c\) for odd \(p<q\) and any distinct odd \(r\). |
| `so_twice_prime_powers` | \(2p^a r^c\) with the finite ternary digit test modulo \(r\). |
| `so_242_mul_31_pow` | \(242\cdot31^c\) for every \(c\), with the digit test discharged. |
| `so_four_pq` | \(4pq\) for every pair of odd primes \(p<q\). |

The standalone command exited successfully. Each report contained only `propext`, `Classical.choice`, and `Quot.sound`. The arbitrary-base statements, the extension to arbitrary binary exponent under a weight condition, and the additional arithmetic corollaries have written proofs. The earlier coordinator verification covers the two-prime file. T5 awaits separate coordinator review. [Proofs and conditions](PROOF-three-primes.md)

## Local invariants and finite audit

At \(60=12\cdot5\), divisor sets \(\{1,4,6,15\}\) and \(\{1,3,5,20\}\) have degree 30, and both normalized first histograms modulo 5 are \((1,2,4,0,5)\). Their order-five eigenvalues are \(-5\) and 0. The order-120 example in the proof also preserves that distinguished eigenvalue and the parity character. Before formalization I tested the ordinary-spectrum layer decoder on all 2,048 symbols at each of 315, 525 and 735 and looked for first-layer collisions on bases 6, 12, 18, 20, 45 and 63.

After deriving the lifts, I tested every prime-power split of every \(2\le n\le2000\). For the selected-row condition the program removes the anchor and computes the intersection and union of **all** subsets yielding each possible count. A row whose membership ever varies cannot qualify. For the remaining rows, ternary injectivity is equivalent to absence of a nonzero kernel difference with integer coordinates in \([-2,2]\). The audit uses exact row reduction modulo the prime and enumerates the allowed free coordinates when needed. It also checks \(M^2=mI\) and each column of each qualifying layer increment against the divisor–Möbius formula.

| Test through 2000 | Result |
|---|---:|
| Prime-power splits tested | 4,454 |
| Splits passing the selected-row criterion | 2,438 |
| Orders passing in some direction | 1,613, including 330 with exactly three primes |
| Direct column-increment identities checked | 112,145 |
| Full symbols covered at those orders, including complements | 182,321,992 |
| Even orders passing the separate binary lift | 805, including 355 multiples of four |
| Full symbols covered at those even orders | 63,289,142 |
| Distinct orders and symbols in the union | 1,841 orders, 245,054,918 symbols |

All hypotheses were tested across the interval, and every symbol was covered at every order where either lift applies. The unchanged verifier uses deterministic hash screening; every tie goes to an exact comparison. There were no ties. At the other 158 orders neither test yields a conclusion. The earlier attempt has its own full-interval record. Separately, at \(232562=242\cdot31^2\) exact Gray-code enumeration produced 131,072 distinct sorted histograms for 131,072 symbols.

## Counterexample search above 3000

The order-60 collision motivates testing its products by 53 and 59. The stronger order-120 and order-180 configurations motivate 3480 and the two 36-divisor orders. The five-prime searches exercise more simultaneous multiplicity coincidences. The unchanged verifier's degree and even/odd reductions are documented in the original notes. [Search reductions](NOTES.md#exact-search-methods-2026-11-26)

| Order | Divisors | Symbols covered | Method |
|---:|---:|---:|---|
| 3060 | 36 | 34,359,738,368 | All, even/odd split |
| 3180 | 24 | 8,388,608 | All, direct |
| 3420 | 36 | 34,359,738,368 | All, even/odd split |
| 3480 | 32 | 2,147,483,648 | All, even/odd split |
| 3540 | 24 | 8,388,608 | All, direct |
| 3570 | 32 | 2,147,483,648 | All, direct, five distinct primes |
| 9240 | 64 | 7,666,240 | All symbols of at most five shells, five distinct primes |

There were zero final ties. The direct scan at 3570 took 22.5 s and the sparse scan at 9240 took 0.73 s. The three even/odd scans took 5.41, 4.74 and 0.27 s respectively, exclusive of compilation.

The second search allowed **arbitrary common lower slices** at orders \(60\ell^k\), with two different top slices chosen from actual order-60 residue collisions. All 2,048 loopless order-60 symbols gave 504 unordered pairs with equal degree and equal histogram folded modulo five. Exactly 24 pairs give different labelled first layers on base 12. Each top slice uses one of the original loopless symbols, so the shell of order \(\ell^k\) is absent on both sides. At levels \(0\le j<k\), every common bit is free except the forbidden identity at level zero.

Let \(B,C\) be the two base Fourier vectors at the top, \(L=\ell^{k-1}\), and \(x=M\sum_{j<k}\varphi(\ell^j) f_j\) the common centre. All layers below \(k-1\) are identical and cancel. The two exceptional values over row \(s\) are \(x_s-L B_s\) and \(x_s+(\ell-1)L B_s\) with multiplicities \((\ell-1)w_s,w_s\); replace \(B\) by \(C\) for the other symbol. Expanding equality of third moments and dividing by \(\ell(\ell-1)L^2\) gives
\[
 3\sum_s w_s x_s(B_s^2-C_s^2)=-(\ell-2)L\sum_s w_s(B_s^3-C_s^3).
\]
The left side is linear in the common bits. Interval and gcd tests reject impossible targets. Meet-in-the-middle enumeration finds every solution of the surviving scalar equations, and the two exact exceptional histograms are compared for each solution.

The orders used primes \(7\le\ell\le97\), \(k=1,2\) with \(60\ell^k>3000\), together with \(\ell=7\), \(3\le k\le10\). This gives 39 orders up to **16,948,514,940**. Only 12 seed/order combinations survived the interval and gcd tests: nine at \(\ell=11\), two at 17 and one at 23, all with \(k=2\). They gave 18,598, 2,556 and 94 exact histogram comparisons respectively. No collision survived. This excludes 24 specified exchanges at each order. The large endpoint is not an exhaustive interval bound.

## Replay

From the repository root, run the capped commands serially. The Python blocks below form one script. It reuses the unchanged verifier and builds its C++ executables in the T5 scratch directory. The two interval enumerations print one line per order. The full replay takes about a minute, depending on the machine.

~~~sh
(cd lean && ./capped.sh -m 8G lake env lean ../results/so-integral-circulant/So3.lean)
mkdir -p .scratch/so-integral-circulant
awk '/^~~~python$/{code=1;next} /^~~~$/{code=0;next} code' results/so-integral-circulant/NOTES-three-primes.md > .scratch/so-integral-circulant/replay.py
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=results/so-integral-circulant lean/capped.sh -m 8G python3 .scratch/so-integral-circulant/replay.py
~~~

### Selected-row audit and direct enumeration

~~~python
from collections import Counter
from itertools import product
from verify import divisors, factors, phi, ramanujan
from functools import cache

@cache
def base(m):
    ds = divisors(m)
    weights = [phi(s) for s in ds]
    M = [[ramanujan(t,m//s) for t in ds] for s in ds]
    assert all(sum(M[i][k]*M[k][j] for k in range(len(ds))) ==
               m*(i==j) for i in range(len(ds)) for j in range(len(ds)))
    # For each attainable count, track the intersection and union of all
    # subsets with that count. Membership is fixed if the two masks agree.
    masks = {0:(0,0)}
    for i,w in enumerate(weights[1:],1):
        following = masks.copy()
        for z,(always,ever) in masks.items():
            lo,hi = always | (1<<i), ever | (1<<i)
            if z+w in following:
                a,b = following[z+w]; lo &= a; hi |= b
            following[z+w] = lo,hi
        masks = following
    ambiguous = 0
    for lo,hi in masks.values(): ambiguous |= lo^hi
    keep = [i for i in range(len(ds)) if not (ambiguous>>i & 1)]
    return ds,M,keep

def separates(M,keep,r):
    d=len(M)
    if r==2: return False
    if len(keep)==d: return True  # M²=mI, checked exactly
    if 3**d > r**len(keep): return False
    rows = [[x%r for x in M[i]] for i in keep]
    pivots=[]
    for j in range(d):
        h=len(pivots)
        hit=next((i for i in range(h,len(rows)) if rows[i][j]),None)
        if hit is None: continue
        pivots.append(j)
        rows[h],rows[hit]=rows[hit],rows[h]
        inv=pow(rows[h][j],-1,r)
        rows[h]=[x*inv%r for x in rows[h]]
        for i,row in enumerate(rows):
            if i!=h and row[j]:
                rows[i]=[(x-row[j]*y)%r for x,y in zip(row,rows[h])]
    assert len(pivots)==len(keep)
    free=[j for j in range(d) if j not in pivots]
    allowed={x%r for x in range(-2,3)}
    for z in product(allowed,repeat=len(free)):
        if any(z) and all((-sum(row[j]*x for j,x in zip(free,z)))%r in allowed for row in rows):
            return False
    return True

stats=Counter()
eligible=set()
families=set()
for n in range(2,2001):
    for r,c in factors(n):
        m=n//r**c
        ds,M,keep=base(m)
        ok=separates(M,keep,r)
        stats['splits']+=1
        if not ok: continue
        stats['qualified']+=1
        eligible.add(n)
        # Test all shell columns, row weights and valuation levels against
        # the original formula. Include the identity column as a stronger test.
        for i,s in enumerate(ds):
            for h in range(c+1):
                assert phi(s*r**(c-h))==phi(s)*phi(r**(c-h))
                assert sum(phi(r**k) for k in range(c-h+1))==r**(c-h)
                for j,t in enumerate(ds):
                    for k in range(c+1):
                        col=ramanujan(t*r**k,(m//s)*r**h)
                        prev=ramanujan(t*r**k,(m//s)*r**(h-1)) if h else 0
                        assert col-prev==r**h*M[i][j]*((k==h)-(k==h+1))
                        stats['increments']+=1
        if len(factors(n))==3:
            families.add(n)
print(stats, 'orders',len(eligible),'three-prime orders',len(families))
print('three-prime max rank',max(map(lambda n:len(divisors(n)),families)))
from pathlib import Path
import verify
verify.SCRATCH=Path(".scratch/so-integral-circulant").resolve()
print('represented',sum(2**(len(divisors(n))-1) for n in eligible),flush=True)
verify.search((n,len(divisors(n))-1) for n in sorted(eligible))
~~~

### Binary lift and direct enumeration

~~~python
from collections import Counter
from itertools import product
from pathlib import Path
import verify
from verify import divisors,factors,phi,ramanujan

def free(weights,limit):
    # Detect two representations by shifts of the bitset of old sums.
    sums=1
    for w in weights:
        total=sums
        for digit in range(1,limit+1):
            part=sums << (digit*w)
            if total & part: return False
            total |= part
        sums=total
    return True

eligible=set()
for n in range(2,2001,2):
    c=factors(n)[0][1]; m=n//(2**c)
    if free([phi(t) for t in divisors(m)],2**max(c-2,0)): eligible.add(n)
print('binary lift',len(eligible),'orders;',sum(1 for n in eligible if n%4==0),
      'multiples of 4',flush=True)
verify.SCRATCH=Path('.scratch/so-integral-circulant').resolve()
verify.search((n,len(divisors(n))-1) for n in sorted(eligible))
~~~

### Concrete obstruction and exact profiles at 232562

~~~python
from collections import Counter
from verify import divisors,phi,ramanujan

def spectrum(n,D):
    return [sum(ramanujan(n//d,k) for d in D) for k in range(n)]
for n,r,D,F in [(60,5,(15,6,4,1),(20,5,3,1)),(120,5,(3,5,8,30),(3,5,6,20))]:
    a,b=spectrum(n,D),spectrum(n,F)
    print(n,'degrees',a[0],b[0],'folds',Counter(x%r for x in a))
    assert a[0]==b[0] and Counter(x%r for x in a)==Counter(x%r for x in b) and Counter(a)!=Counter(b)
    if n==120:
        print('singleton and order-five anchors',a[60],b[60],a[24],b[24])
        print('first layers',[[v[(n//r)//s] for s in divisors(n//r)] for v in (a,b)])
        assert 10 in a and 10 not in b
# Exhaust every symbol using Gray-code updates of exact eigenvalues and exact
# sorted (value,multiplicity) profiles. Memory below 300 MB.
n=242*31**2
ds=divisors(n); w=[phi(n//g) for g in ds]
matrix=[[ramanujan(t,g) for g in ds] for t in ds[1:]]
v=[0]*len(ds); seen=set(); prev=0
for i in range(1<<len(matrix)):
    mask=i^(i>>1)
    if i:
        col=(mask^prev).bit_length()-1
        sign=1 if mask>>col & 1 else -1
        v=[x+sign*y for x,y in zip(v,matrix[col])]
    hist=Counter()
    for x,z in zip(v,w): hist[x]+=z
    key=tuple(sorted(hist.items()))
    assert key not in seen
    seen.add(key);prev=mask
print(n,len(seen))
~~~

### Exceptional-layer search

~~~python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
from functools import reduce
from verify import divisors, phi, ramanujan, factors

orders = divisors(60)
weights = list(map(phi, orders))
matrix = [[ramanujan(t, 60//s) for t in orders] for s in orders]
def endpoints(mask):
    return tuple(sum(x for i, x in enumerate(row[1:]) if mask >> i & 1)
                 for row in matrix)
groups = defaultdict(list)
for mask in range(2048):
    b = endpoints(mask)
    folded = tuple(sum(w for v, w in zip(b, weights) if v % 5 == j) for j in range(5))
    groups[b[0], folded].append(b)
seeds = []
for group in groups.values():
    for b, c in combinations(group, 2):
        if all(x == y for s, x, y in zip(orders, b, c) if s % 5 == 0):
            continue
        cubic = sum(w*(x**3-y**3) for w,x,y in zip(weights,b,c))
        linear = [3*sum(w*(x*x-y*y)*row[i] for w,x,y,row in zip(weights,b,c,matrix))
                  for i in range(len(orders))]
        seeds.append((b,c,cubic,linear))
assert len(seeds) == 24

def half_sums(vals):
    out = [0]
    for v in vals:
        out += [x+v for x in out]
    return out

def check_order(ell, k):
    L = ell**(k-1)
    slots = [(phi(ell**j),i) for j in range(k) for i in range(len(orders)) if j or i]
    survivors = tested = 0
    for b,c,cubic,linear in seeds:
        target = -(ell-2)*L*cubic
        coeff = [w*linear[i] for w,i in slots]
        if not sum(min(x,0) for x in coeff) <= target <= sum(max(x,0) for x in coeff):
            continue
        step = reduce(gcd, coeff, 0)
        if (target % step if step else target):
            continue
        survivors += 1
        assert k <= 2, (ell,k)
        split = len(slots)//2
        left = defaultdict(list)
        for mask,total in enumerate(half_sums(coeff[:split])):
            left[total].append(mask)
        for high,total in enumerate(half_sums(coeff[split:])):
            for low in left.get(target-total, ()):
                mask = (high << split) | low
                chosen = [(w,i) for bit,(w,i) in enumerate(slots) if mask >> bit & 1]
                centers = [sum(w*row[i] for w,i in chosen) for row in matrix]
                def profile(v):
                    hist = Counter()
                    for z,y,w in zip(v,centers,weights):
                        hist[y-L*z] += (ell-1)*w
                        hist[y+(ell-1)*L*z] += w
                    return hist
                assert profile(b) != profile(c), (ell,k,mask,b,c)
                tested += 1
    return survivors,tested

cases = [(ell,k) for ell in range(7,98) if factors(ell) == ((ell,1),)
         for k in (1,2) if 60*ell**k > 3000]
cases += [(7,k) for k in range(3,11)]
outputs = [(ell,k,*check_order(ell,k)) for ell,k in cases]
print('orders',len(cases),'largest',max(60*ell**k for ell,k in cases))
print('past bounds',[(ell,k,b,t) for ell,k,b,t in outputs if b])
print('represented backgrounds',sum(24*(1 << (12*k-1)) for _,k in cases))
~~~

### Whole-order and sparse searches above 3000

~~~python
import verify
verify.SCRATCH=Path(".scratch/so-integral-circulant").resolve()
verify.search([(3180,23), (3540,23), (3570,31), (9240,5)])
engine=verify.engine(verify.SPLIT, "split")
for n in (3060,3420,3480):
    verify.even_odd_search(n,engine)
~~~
