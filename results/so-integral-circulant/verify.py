"""Exact search and decoder checks. Run from the repository root via lean/capped.sh.
Uses Python's standard library and a single-threaded C++17 inner loop. The default
search needs under 1 GB. Scratch and the compiler's temporary files stay on disk.
"""
import argparse
from collections import Counter
from functools import cache
from itertools import product
from math import gcd, prod
import os
from pathlib import Path
import subprocess
from time import monotonic

SCRATCH = Path(__file__).resolve().parents[2] / ".scratch" / "so-circulant"


@cache
def factors(n):
    result = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            a = 0
            while n % p == 0:
                n //= p
                a += 1
            result.append((p, a))
        p += 1
    if n > 1:
        result.append((n, 1))
    return tuple(result)


def divisors(n):
    return sorted(prod(xs) for xs in product(*[
        [p**i for i in range(a + 1)] for p, a in factors(n)
    ]))


def phi(n):
    return prod((p - 1) * p**(a - 1) for p, a in factors(n))


def mu(n):
    return prod(-1 if a == 1 else 0 for _, a in factors(n))


def ramanujan(m, g):
    return sum(e * mu(m // e) for e in divisors(gcd(m, g)))


def known(n):
    """Unconditional literature families used as the enumeration skip list."""
    if n == 1:
        return True
    f = factors(n)
    exps = [a for _, a in f]
    if len(f) == 1 or (len(f) == 2 and (1 in exps or exps == [2, 2])):
        return True
    if exps == [1, 1, 1]:
        return True
    if f[0][0] == 2:
        if f[0][1] != 1:
            return False
        f = f[1:]
    prefix = 1
    for p, a in f:
        if prefix >= p:
            return False
        prefix *= p**a
    return len(f) >= 2


# Each degree is a separate bucket. Meet in the middle lists exactly its symbols.
# Equal spectra have equal degree and equal weighted sum of ANY function of the
# eigenvalues. Unsigned wraparound below is intentional arithmetic modulo 2^64.
# A tie ALWAYS goes to an exact profile comparison, even a three-way hash tie.
COMMON = r"""
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;
using U = uint64_t;
using Row = vector<int>;
struct Part { U mask; Row values; };
struct Entry {
    U key, mask;
    bool operator<(const Entry& b) const { return key < b.key; }
};
U mix(U x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}
// Entries sharing the full key must also share its low bits. In large degree
// buckets sort only entries whose low-bit bin was hit more than once.
void retain_possible_ties(vector<Entry>& bucket,size_t threshold=262144) {
    if (bucket.size() < threshold) return;
    size_t slots = 64;
    while (slots < 16 * bucket.size()) slots *= 2;
    vector<U> seen(slots/64), repeated(slots/64);
    for (const auto& e : bucket) {
        size_t slot = e.key & (slots-1);
        U bit = U(1) << (slot%64);
        repeated[slot/64] |= seen[slot/64] & bit;
        seen[slot/64] |= bit;
    }
    size_t keep = 0;
    for (const auto e : bucket) {
        size_t slot = e.key & (slots-1);
        if (repeated[slot/64] & (U(1) << (slot%64))) bucket[keep++] = e;
    }
    bucket.resize(keep);
}
void halves(int i, int end, int remaining, U mask, const Row& v,
            const vector<Row>& cols, vector<vector<Part>>& groups) {
    if (i == end) { groups[v.back()].push_back({mask,v}); return; }
    halves(i+1,end,remaining,mask,v,cols,groups);
    if (!remaining) return;
    Row next(v);
    for (size_t j=0;j<v.size();++j) next[j]+=cols[i][j];
    halves(i+1,end,remaining-1,mask|(U(1)<<i),next,cols,groups);
}
"""

ENGINE = COMMON + r"""
int main() {
    int n,t,limit;
    while (cin >> n >> t >> limit) {
        if (t > 64 || n > 1000000) throw runtime_error("input outside engine bounds");
        Row w(t);
        for (int& x:w) cin >> x;
        vector<Row> cols(t-1,Row(t));
        for (auto& col:cols) for(int& x:col) cin >> x;
        // Complementing both symbols preserves cospectrality. Only full mode
        // uses this reduction; sparse mode compares every admitted degree.
        vector<vector<Part>> left(n),right(n);
        int middle=(t-1)/2;
        halves(0,middle,limit,0,Row(t),cols,left);
        halves(middle,t-1,limit,0,Row(t),cols,right);
        vector<U> table(2*n+1);
        for (int i=0;i<=2*n;++i) table[i]=mix(i);
        auto profile=[&](U mask){
            map<int,int> h;
            for(int j=0;j<t;++j) {
                int v=0;
                for(int i=0;i<t-1;++i) if(mask>>i & 1) v+=cols[i][j];
                h[v]+=w[j];
            }
            return h;
        };
        U visited=0,ties=0,represented=0;
        vector<Entry> bucket;
        bool full=limit==t-1;
        if (!full)
            for(auto& group:right)
                sort(group.begin(),group.end(),[](const Part& a,const Part& b){
                    return __builtin_popcountll(a.mask)<__builtin_popcountll(b.mask);
                });
        for(int d=0;d<=(full?(n-1)/2:n-1);++d) {
            bucket.clear();
            for(int a=0;a<=d;++a) {
                if(right[d-a].empty()) continue;
                for(const auto& x:left[a])
                for(const auto& y:right[d-a]) {
                    U mask=x.mask|y.mask;
                    if(!full && __builtin_popcountll(mask)>limit) break;
                    U h=0;
                    for(int j=0;j<t;++j)
                        h+=U(w[j])*table[n+x.values[j]+y.values[j]];
                    bucket.push_back({h,mask});
                }
            }
            visited+=bucket.size();
            represented+=bucket.size()*(full && 2*d<n-1 ? 2ULL:1ULL);
            retain_possible_ties(bucket);
            sort(bucket.begin(),bucket.end());
            for(size_t i=0;i<bucket.size();++i)
                for(size_t j=i+1;j<bucket.size() && bucket[i].key==bucket[j].key;++j) {
                    ++ties;
                    if(profile(bucket[i].mask)==profile(bucket[j].mask)) {
                        cout<<"WITNESS "<<n<<" "<<bucket[i].mask<<" "<<bucket[j].mask<<endl;
                        return 1;
                    }
                }
        }
        cout<<n<<" "<<visited<<" "<<represented<<" "<<ties<<endl;
    }
}
"""


def engine(source=ENGINE, name="search"):
    SCRATCH.mkdir(parents=True, exist_ok=True)
    src = SCRATCH / (name + ".cpp")
    exe = SCRATCH / name
    src.write_text(source)
    subprocess.run(["c++", "-std=c++17", "-O3", str(src), "-o", str(exe)],
                   env={**os.environ, "TMPDIR": str(SCRATCH)}, check=True)
    return exe


def search(jobs):
    exe = engine()
    totals = Counter()
    from math import comb
    for n, limit in jobs:
        start = monotonic()
        ds = divisors(n)
        t = len(ds)
        limit = min(limit, t - 1)
        weights = [phi(n // g) for g in ds]
        cols = [[ramanujan(n // d, g) for g in ds] for d in ds[:-1]]
        data = [n, t, limit, *weights, *(v for col in cols for v in col)]
        run = subprocess.run([exe], input=" ".join(map(str, data)), text=True,
                             stdout=subprocess.PIPE)
        if run.returncode:
            raise RuntimeError(f"order {n}, bit order {ds[:-1]}: {run.stdout}")
        order, visited, represented, ties = map(int, run.stdout.split())
        expected = sum(comb(t - 1, k) for k in range(limit + 1))
        if order != n or expected != represented:
            raise ArithmeticError((n, expected, represented))
        print(n, t, limit, visited, represented, ties, f"{monotonic()-start:.3f}s", flush=True)
        totals.update(orders=1, visited=visited, represented=represented, ties=ties)
    print(dict(totals))


def transform(matrix, vector):
    return [sum(x * y for x, y in zip(row, vector)) for row in matrix]


@cache
def base_transform(m):
    orders = divisors(m)
    matrix = [[ramanujan(t, m // s) for t in orders] for s in orders]
    descending = sorted(range(1, len(orders)), key=lambda i: phi(orders[i]), reverse=True)
    smaller = 0
    for i in reversed(descending):
        if phi(orders[i]) <= smaller:
            raise ValueError("nontrivial character weights must be superincreasing")
        smaller += phi(orders[i])
    return orders, [phi(x) for x in orders], descending, matrix


def label_residues(counts, degree_residue, weights, descending):
    labels = [degree_residue] * len(weights)
    counts[degree_residue] -= 1
    for i in descending:
        possible = [v for v, count in counts.items() if count >= weights[i]]
        if len(possible) != 1:
            raise ArithmeticError("ambiguous or missing base character block")
        labels[i] = possible[0]
        counts[labels[i]] -= weights[i]
    if any(counts.values()):
        raise ArithmeticError("unassigned residue multiplicity")
    return labels


def decode_layers(m, q, b, spectrum):
    """Input only the order parameters and unlabelled full histogram."""
    orders, weights, descending, matrix = base_transform(m)
    inv_m = pow(m, -1, q)
    degree = max(spectrum)
    remaining = spectrum.copy()
    previous = [0] * len(orders)
    differences = []
    for h in range(b + 1):
        scale = q**h
        modulus = q * scale
        copies = q**(b - h)
        counts = Counter()
        for value, count in remaining.items():
            counts[value % modulus] += count
        if any(w % copies for w in counts.values()):
            raise ArithmeticError("inexact normalization")
        labels = label_residues(Counter({r: w // copies for r, w in counts.items()}),
                                degree % modulus, weights, descending)
        increments = [(r - old) % modulus for r, old in zip(labels, previous)]
        if any(v % scale for v in increments):
            raise ArithmeticError("incompatible lower digits")
        residues = [(v * inv_m) % q for v in transform(matrix, [v // scale for v in increments])]
        delta = [-1 if v == q-1 else v for v in residues]
        if any(v not in (-1, 0, 1) for v in delta):
            raise ArithmeticError("non-binary layer difference")
        differences.append(delta)
        previous = [old + scale * v for old, v in zip(previous, transform(matrix, delta))]
        for value, w in zip(previous, weights):
            remaining[value] -= w * phi(copies)
            if remaining[value] < 0:
                raise ArithmeticError("layer absent from input spectrum")
            if remaining[value] == 0:
                del remaining[value]
    if remaining:
        raise ArithmeticError("unused input eigenvalues")
    layer = [0] * len(orders)
    selected_orders = set()
    for j in reversed(range(b + 1)):
        layer = [x + y for x, y in zip(layer, differences[j])]
        if any(v not in (0, 1) for v in layer):
            raise ArithmeticError("invalid reconstructed symbol")
        selected_orders.update(t * q**j for t, bit in zip(orders, layer) if bit)
    return selected_orders


def decode_large_prime(m, q, b, spectrum):
    """Return the b+1 unlabelled spectra of the fibres on Z/m."""
    if q <= m:
        raise ValueError("this decoder needs q > m")
    degree = max(spectrum)
    nontrivial = spectrum.copy()
    nontrivial[degree] -= 1
    # Discard all rows for nontrivial q-characters modulo q-1. One copy of
    # the joint trivial row was removed, so even q=m+1 causes no wraparound.
    retained = {v: w % (q-1) for v, w in nontrivial.items() if w % (q-1)}
    if sum(retained.values()) != m-1:
        raise ArithmeticError("incorrect size of trivial q-frequency slice")
    spectra = [Counter() for _ in range(b + 1)]

    def unpack(value, weight, trivial):
        for j, histogram in enumerate(spectra):
            radix = q if j else q-1
            # Nontrivial rows lie in [-m/2,(m-2)/2] for the loopless
            # first fibre, and in [-m/2,m/2] for all subsequent fibres.
            lower = 0 if trivial else -(m//2)
            digit = lower + (value - lower) % radix
            histogram[digit] += weight
            value = (value - digit) // radix
        if value:
            raise ArithmeticError("mixed-radix overflow")

    unpack(degree, 1, True)
    for v, w in retained.items():
        unpack(v, w, False)
    return spectra


def check_decoder():
    from random import Random
    rng = Random(7306)
    # Include q=3 (the two signs are the two nonzero residues), p=2
    # (two initial singleton frequency classes), and q smaller than p.
    cases = [(8, 3, 2, None), (4, 3, 3, None), (8, 3, 3, None),
             (25, 3, 3, None), (9, 5, 2, None), (15, 7, 2, None),
             (256, 3, 8, 1000), (125, 7, 5, 1000)]
    large = [(4, 5, 3, None), (12, 13, 1, None), (12, 13, 3, 1000),
             (60, 61, 2, 1000)]
    for m, q, b, sample in cases + large:
        n = m * q**b
        ds = divisors(n)
        shells = ds[1:]  # additive orders, with the identity omitted
        cols = [[ramanujan(t, g) for g in ds] for t in shells]
        weights = [phi(n // g) for g in ds]
        via_large_prime = (m, q, b, sample) in large
        lookup = {}
        if via_large_prime:
            base = divisors(m)
            columns = [[ramanujan(t, g) for g in base] for t in base]
            for bits in range(1 << len(base)):
                symbol = [i for i in range(len(base)) if bits >> i & 1]
                histogram = Counter()
                for j, g in enumerate(base):
                    histogram[sum(columns[i][j] for i in symbol)] += phi(m // g)
                key = tuple(sorted(histogram.items()))
                if key in lookup:
                    raise ArithmeticError("base already ambiguous")
                lookup[key] = [base[i] for i in symbol]
        if sample is None:
            masks = range(1 << len(shells))
        else:
            masks = [0, (1 << len(shells))-1, *(1 << i for i in range(len(shells))),
                     *(rng.getrandbits(len(shells)) for _ in range(sample))]
        start = monotonic()
        for mask in masks:
            expected = {t for i, t in enumerate(shells) if mask >> i & 1}
            values = [0] * len(ds)
            for t, col in zip(shells, cols):
                if t in expected:
                    values = [v + x for v, x in zip(values, col)]
            spectrum = Counter()
            for v, w in zip(values, weights):
                spectrum[v] += w
            if via_large_prime:
                layers = decode_large_prime(m, q, b, spectrum)
                recovered = {t*q**j for j, layer in enumerate(layers)
                             for t in lookup[tuple(sorted(layer.items()))]}
            else:
                recovered = decode_layers(m, q, b, spectrum)
            if recovered != expected:
                raise ArithmeticError((n, mask))
        print(f"decoder m={m} q={q} b={b} n={n} cases={len(masks)} "
              f"elapsed={monotonic()-start:.2f}s", flush=True)


def binary_solution(vectors, target):
    """Solve sum z_i v_i = target, z_i in {0,1}, returning the chosen indices."""
    cols = sorted(((v, i) for i, v in vectors if any(v)),
                  key=lambda item: max(map(abs, item[0])), reverse=True)
    zero = (0,) * len(target)
    bounds = [(zero, zero, zero)]
    for v, _ in reversed(cols):
        low, high, step = bounds[-1]
        bounds.append((tuple(x + min(y, 0) for x, y in zip(low, v)),
                       tuple(x + max(y, 0) for x, y in zip(high, v)),
                       tuple(gcd(x, y) for x, y in zip(step, v))))
    bounds.reverse()

    @cache
    def solve(i, rhs):
        if not any(rhs):
            return ()
        low, high, step = bounds[i]
        if any(x < a or x > b or (g and x % g)
               for x, a, b, g in zip(rhs, low, high, step)):
            return None
        v, index = cols[i]
        take = solve(i+1, tuple(x-y for x, y in zip(rhs, v)))
        if take is not None:
            return (index, *take)
        return solve(i+1, rhs)

    answer = solve(0, target)
    solve.cache_clear()
    return answer


def profile_of_selection(matrix, weights, picked):
    profile = Counter()
    for row, weight in zip(matrix, weights):
        profile[sum(row[i] for i in picked)] += weight
    return profile


def trade_search(n):
    """All exchanges of two eigenvalues on <=4 changed character-order classes."""
    from collections import defaultdict
    from itertools import combinations
    ds = divisors(n)
    matrix = [[ramanujan(t, n // s) for t in ds] for s in ds]
    weights = [phi(s) for s in ds]
    blocks = {}
    for k in (1, 2, 3):
        grouped = defaultdict(list)
        for group in combinations(range(1, len(ds)), k):
            grouped[sum(weights[i] for i in group)].append(group)
        blocks[k] = grouped
    balanced = binary = 0
    for small, large in ((1, 1), (1, 2), (1, 3), (2, 2)):
        for weight, groups in blocks[small].items():
            for plus in groups:
                for minus in blocks[large].get(weight, ()):
                    if small == large and plus >= minus or any(i in minus for i in plus):
                        continue
                    balanced += 1
                    image = []
                    magnitude = 0
                    for row in matrix:
                        value = sum(row[i] for i in plus) - sum(row[i] for i in minus)
                        if value:
                            if magnitude and abs(value) != magnitude:
                                break
                            magnitude = abs(value)
                        image.append(value)
                    if len(image) != len(ds) or n % magnitude:
                        continue
                    binary += 1
                    jump = n // magnitude
                    fixed = {i for i, x in enumerate(image) if x < 0}
                    others = plus[1:] + minus
                    columns = [tuple(matrix[i][t] - matrix[plus[0]][t] for i in others)
                               for t in range(len(ds))]
                    rhs = tuple((jump if i in minus else 0) - sum(columns[t][j] for t in fixed)
                                for j, i in enumerate(others))
                    free = [(i, columns[i]) for i in range(1, len(ds)) if not image[i]]
                    chosen = binary_solution(free, rhs)
                    if chosen is not None:
                        before = fixed | set(chosen)
                        after = set(chosen) | {i for i, x in enumerate(image) if x > 0}
                        if before == after or (profile_of_selection(matrix, weights, before) !=
                                               profile_of_selection(matrix, weights, after)):
                            raise ArithmeticError("inconsistent exchange solution")
                        raise RuntimeError(("WITNESS", n, [n//ds[i] for i in before],
                                            [n//ds[i] for i in after]))
    print(f"trade {n} balanced={balanced} binary={binary}", flush=True)


def short_permutations(n):
    """Test every product of two distinct equal-weight row transpositions."""
    from itertools import combinations
    ds = divisors(n)
    matrix = [[ramanujan(t, n // s) for t in ds] for s in ds]
    weights = [phi(s) for s in ds]
    moves = []
    for s, t in combinations(range(1, len(ds)), 2):
        if weights[s] == weights[t]:
            moves.append((s, t, tuple(row[s]-row[t] for row in matrix)))
    checked = ternary = 0
    for (s, t, v), (r, u, w) in combinations(moves, 2):
        # M^2=nI. Any putative binary-symbol difference must lie in the
        # rational span of v,w. Its two pivot entries determine it uniquely.
        i = next(j for j in range(len(ds)) if v[j] or w[j])
        j = next(j for j in range(i+1, len(ds)) if v[i]*w[j] != w[i]*v[j])
        det = v[i]*w[j] - w[i]*v[j]
        allowed = (0, det, -det)
        checked += 1
        for di, dj in product((-1, 0, 1), repeat=2):
            if not (di or dj):
                continue
            a = di*w[j] - dj*w[i]
            b = dj*v[i] - di*v[j]
            diff = []
            for x, y in zip(v, w):
                value = a*x + b*y
                if value not in allowed:
                    break
                diff.append(value // det)
            if len(diff) != len(ds):
                continue
            ternary += 1
            rows = sorted({s, t, r, u})
            permutation = list(range(len(ds)))
            permutation[s], permutation[t] = permutation[t], permutation[s]
            permutation[r], permutation[u] = permutation[u], permutation[r]
            # The opposite composition is the inverse. Reversing a witness
            # would give the tested composition, and both signs were tried.
            forced = {i for i, delta in enumerate(diff) if delta < 0}
            cols = [tuple(matrix[permutation[k]][i]-matrix[k][i] for k in rows)
                    for i in range(len(ds))]
            rhs = tuple(sum(x*y for x, y in zip(matrix[k], diff)) -
                        sum(cols[i][l] for i in forced) for l, k in enumerate(rows))
            free = [(i, cols[i]) for i in range(1, len(ds)) if diff[i] == 0]
            chosen = binary_solution(free, rhs)
            if chosen is not None:
                before = set(chosen) | forced
                after = set(chosen) | {i for i, delta in enumerate(diff) if delta > 0}
                if before == after or (profile_of_selection(matrix, weights, before) !=
                                       profile_of_selection(matrix, weights, after)):
                    raise ArithmeticError("inconsistent permutation solution")
                raise RuntimeError(("WITNESS", n, [n//ds[i] for i in before],
                                    [n//ds[i] for i in after]))
    print(f"two transpositions {n} patterns={checked} ternary={ternary}", flush=True)


# On n=2*d*m, d a power of two and m odd, even connections alone give two
# copies of the graph H of order n/2. Odd connections split only the odd-order
# frequency classes of H into two opposite shifts. See the proof in NOTES.md.
SPLIT = COMMON + r"""
#include <array>
template<int R> struct SplitSearch {
    using BaseRow = array<int,R>;
    static constexpr U odd_count=U(1)<<R;
    using Masks=array<U,(odd_count+63)/64>;
    struct Odd {
        U mask;
        BaseRow shift;
    };
    struct Even {
        U mask, unchanged_key;
        BaseRow center;
        vector<pair<int,int>> counts;
        Row room;
        Masks allowed{};
        array<int,4> classes{};
        array<int64_t,4> second{};
        Row upper;
        U moment_key=0;
    };
    int n, d, t, middle;
    Row weights, orders, changed;
    vector<Row> cols;
    BaseRow base_orders, base_weights, special;
    array<BaseRow,R> matrix;
    vector<vector<Odd>> odd_groups;
    vector<const Odd*> odd_lookup;
    struct Difference {
        struct Term { int weight, left, right; };
        vector<Term> terms;
        int budget=120;
        using Polynomial=map<int,int>;
        static void add(Polynomial& poly,int pos,int value) {
            if(!(poly[pos]+=value)) poly.erase(pos);
        }
        static void place(Polynomial& poly,const Term& row,int center) {
            for(int sign:{-1,1}) {
                add(poly,center+sign*row.left,row.weight);
                add(poly,center+sign*row.right,-row.weight);
            }
        }
        // Relax the problem by letting each centre translate independently.
        // A nonzero coefficient must be cancelled by an unused opposite term.
        // An exhausted search budget retains the pair for the exact check.
        bool possible(unsigned remaining,const Polynomial& residual) {
            if(!remaining) return residual.empty();
            if(--budget<0) return true;
            if(residual.empty()) {
                int row=__builtin_ctz(remaining);
                Polynomial next;
                place(next,terms[row],0);
                return possible(remaining^(1U<<row),next);
            }
            auto pivot=max_element(residual.begin(),residual.end(),[](auto x,auto y) {
                return abs(x.second)<abs(y.second);
            });
            auto [value,coefficient]=*pivot;
            int capacity=0,unit=0;
            for(size_t i=0;i<terms.size();++i) if(remaining>>i & 1) {
                const auto& t=terms[i];
                int gap=coefficient>0?t.right:t.left;
                capacity+=t.weight*(gap?1:2);
                unit=gcd(unit,t.weight);
            }
            if(capacity<abs(coefficient) || coefficient%unit) return false;
            for(size_t i=0;i<terms.size();++i) if(remaining>>i & 1) {
                int gap=coefficient>0?terms[i].right:terms[i].left;
                for(int sign:{-1,1}) {
                    if(!gap && sign>0) continue;
                    Polynomial next=residual;
                    place(next,terms[i],value+sign*gap);
                    if(possible(remaining^(1U<<i),next)) return true;
                }
            }
            return false;
        }
    };
    vector<pair<const Odd*,const Odd*>> candidate_odds;
    vector<const Odd*> fixed_odds;
    bool use_pair_list=false;
    array<vector<bool>,R> shift_size;
    array<vector<Masks>,R> shift_masks;
    array<Row,R> gaps;
    Row heavy;
    bool use_moments=false;
    vector<vector<int>> possible_second;
    vector<vector<int>> second_by_mask;
    vector<vector<U>> second_bits;
    vector<int> second_unit;
    vector<U> table;
    vector<const Row*> low, high;
    U visited=0, repeated_even=0, eligible_even=0, unfiltered_even=0;
    U cross_graphs=0, moment_keys=0, fixed_centers=0, ties=0;
    SplitSearch(int n_, int d_, int t_) : n(n_), d(d_), t(t_), middle((t-1)/2),
        weights(t), orders(t-1), changed(t), cols(t-1,Row(t)), odd_groups(n/(2*d)+1),
        table(2*n+1), low(1<<middle), high(1<<(t-1-middle)) {
        for(int& x:weights) cin>>x;
        for(int& x:orders) cin>>x;
        for(Row& col:cols) for(int& x:col) cin>>x;
        for(int& x:base_orders) cin>>x;
        for(int& x:base_weights) cin>>x;
        for(int& x:special) { cin>>x; changed.at(x)=true; }
        for(auto& row:matrix) for(int& x:row) cin>>x;
        for(int i=0;i<=2*n;++i) table[i]=mix(i);
        for(auto& possible:shift_size) possible.resize(n/(2*d)+1);
        if(R>=9) for(auto& masks:shift_masks) masks.resize(n/(2*d)+1);
        for(U mask=0;mask<odd_count;++mask) {
            Odd o{mask,{}};
            int degree=0;
            for(int j=0;j<R;++j) if(mask>>j & 1) {
                degree+=base_weights[j];
                for(int s=0;s<R;++s) o.shift[s]+=d*matrix[s][j];
            }
            odd_groups.at(degree).push_back(o);
            for(int s=1;s<R;++s) {
                int size=abs(o.shift[s])/d;
                shift_size[s][size]=true;
                if(R>=9) shift_masks[s][size][mask/64] |= U(1)<<(mask%64);
            }
        }
        odd_lookup.resize(odd_count);
        for(const auto& group:odd_groups) for(const auto& o:group) odd_lookup[o.mask]=&o;
        for(int s=1;s<R;++s) {
            heavy.push_back(s);
            for(size_t k=0;k<shift_size[s].size();++k) if(shift_size[s][k]) gaps[s].push_back(k);
        }
        sort(heavy.begin(),heavy.end(),[&](int i,int j){return base_weights[i]>base_weights[j];});
        if(heavy.size()>4) heavy.resize(4);
        use_moments=R>=9 && d<=4 && n/(2*d)<=800;
        if(use_moments) prepare_second_moments();
        if(R>=9) check_bin_filter();
    }
    void prepare_second_moments() {
        // For each subset of nontrivial odd character classes, tabulate the
        // exact attainable sums of their weighted squared odd eigenvalues.
        int subsets=1<<(R-1);
        possible_second.resize(subsets);
        second_bits.resize(subsets);
        second_unit.resize(subsets);
        vector<int> totals(subsets);
        for(const Odd* o:odd_lookup) {
            if(o->mask&1) continue; // odd complement preserves all these squares
            for(int set=1;set<subsets;++set) {
                int s=1+__builtin_ctz(unsigned(set));
                int v=o->shift[s]/d;
                totals[set]=totals[set&(set-1)]+base_weights[s]*v*v;
            }
            for(int set=0;set<subsets;++set) possible_second[set].push_back(totals[set]);
        }
        if(d==4) second_by_mask=possible_second;
        for(int set=0;set<subsets;++set) {
            auto& values=possible_second[set];
            sort(values.begin(),values.end());
            values.erase(unique(values.begin(),values.end()),values.end());
            second_bits[set].resize(1+values.back()/64);
            for(int value:values) {
                second_bits[set][value/64]|=U(1)<<(value%64);
                second_unit[set]=gcd(second_unit[set],value);
            }
        }
    }
    bool second_match(int a,int b,int64_t delta) const {
        // Require u_b-u_a=delta. Scan the shorter list, with exact bit lookup.
        if(possible_second[a].size()>possible_second[b].size()) { swap(a,b); delta=-delta; }
        int largest=possible_second[b].back();
        if(delta>largest || -delta>possible_second[a].back()) return false;
        int unit=gcd(second_unit[a],second_unit[b]);
        if(unit && delta%unit) return false;
        for(int x:possible_second[a]) {
            int y=int(x+delta);
            if(y>largest) break;
            if(y>=0 && (second_bits[b][y/64]>>(y%64)&1)) return true;
        }
        return false;
    }
    U top_key(const BaseRow& y, const Odd& o) const {
        U value=0;
        for(int s=0;s<R;++s)
            value+=U(base_weights[s])*(table[n+y[s]+o.shift[s]]+table[n+y[s]-o.shift[s]]);
        return value;
    }
    map<int,int> top_profile(const BaseRow& y, const Odd& o) const {
        map<int,int> profile;
        for(int s=0;s<R;++s) {
            profile[y[s]+o.shift[s]]+=base_weights[s];
            profile[y[s]-o.shift[s]]+=base_weights[s];
        }
        return profile;
    }
    [[noreturn]] void witness(U e1,U o1,U e2,U o2) const {
        cout<<"WITNESS "<<n<<" "<<e1<<" "<<o1<<" "<<e2<<" "<<o2<<endl;
        exit(1);
    }
    U realize(const BaseRow& digits) const {
        U mask=0;
        for(int j=1;j<R;++j) {
            int remaining=digits[j];
            for(int order=d; order; order/=2) {
                int weight=max(1,order/2);
                if(remaining<weight) continue;
                remaining-=weight;
                auto it=find(orders.begin(),orders.end(),order*base_orders[j]);
                if(it==orders.end()) throw runtime_error("missing even shell");
                mask |= U(1)<<(it-orders.begin());
            }
            if(remaining) throw runtime_error("unrealizable centre");
        }
        return mask;
    }
    void screen_fixed_pairs() {
        if(R<9) return;
        U pairs=0;
        for(const auto& group:odd_groups) for(size_t i=0;i<group.size();++i)
        for(size_t j=i+1;j<group.size();++j) {
            ++pairs;
            Difference test;
            for(int s=R-1;s>=1;--s) {
                int a=abs(group[i].shift[s])/d, b=abs(group[j].shift[s])/d;
                if(a!=b) test.terms.push_back({base_weights[s],a,b});
            }
            if(test.possible((1U<<test.terms.size())-1,{}))
                candidate_odds.push_back({&group[i],&group[j]});
        }
        use_pair_list=true;
        vector<bool> used(odd_count);
        for(auto [a,b]:candidate_odds) used[a->mask]=used[b->mask]=true;
        for(const auto& group:odd_groups) for(const auto& o:group)
            if(used[o.mask]) fixed_odds.push_back(&o);
        cerr<<"split "<<n<<" fixed odd pairs "<<candidate_odds.size()<<"/"<<pairs
            <<" survive arbitrary-centre screening"<<endl;
    }
    void fixed_even(int j, BaseRow center, BaseRow& digits) {
        if(use_pair_list && candidate_odds.empty()) {
            fixed_centers=1;
            for(int s=1;s<R;++s) fixed_centers*=d+1;
            return;
        }
        if(j<R) {
            for(int c=0;c<=d;++c) {
                digits[j]=c;
                fixed_even(j+1,center,digits);
                if(j==1 && fixed_centers>=1000000)
                    cerr<<"split "<<n<<" fixed centres through "<<fixed_centers<<endl;
                for(int s=0;s<R;++s) center[s]+=matrix[s][j];
            }
            return;
        }
        ++fixed_centers;
        array<U,odd_count> keys;
        if(use_pair_list) {
            for(const Odd* o:fixed_odds) keys[o->mask]=top_key(center,*o);
            for(auto [a,b]:candidate_odds) if(keys[a->mask]==keys[b->mask]) {
                ++ties;
                if(top_profile(center,*a)==top_profile(center,*b)) {
                    U even=realize(digits);
                    witness(even,a->mask,even,b->mask);
                }
            }
            return;
        }
        for(const auto& group:odd_groups) {
            if(group.size()<2) continue;
            for(size_t i=0;i<group.size();++i) {
                keys[i]=top_key(center,group[i]);
                for(size_t k=0;k<i;++k) if(keys[k]==keys[i]) {
                    ++ties;
                    if(top_profile(center,group[k])==top_profile(center,group[i])) {
                        U even=realize(digits);
                        witness(even,group[k].mask,even,group[i].mask);
                    }
                }
            }
        }
    }
    int row_value(U mask,int j) const {
        return (*low[mask & (low.size()-1)])[j]+(*high[mask>>middle])[j];
    }
    Even describe(U mask,bool include_counts=false) const {
        Even e{mask,0,{},{},{}};
        for(int j=0;j<t;++j) if(!changed[j]) {
            int value=row_value(mask,j);
            e.unchanged_key+=U(2*weights[j])*table[n+value];
            if(include_counts) e.counts.push_back({value,weights[j]});
        }
        if(include_counts) {
            sort(e.counts.begin(),e.counts.end());
            size_t count=0;
            for(auto item:e.counts) {
                if(count && e.counts[count-1].first==item.first) e.counts[count-1].second+=item.second;
                else e.counts[count++]=item;
            }
            e.counts.resize(count);
        }
        for(int s=0;s<R;++s) e.center[s]=row_value(mask,special[s]);
        if(include_counts) describe_bounds(e);
        return e;
    }
    void describe_bounds(Even& e) const {
        if(use_moments) {
            for(const auto& [value,w]:e.counts)
                e.second[(value%d+d)%d]+=int64_t(w)*value*value;
            for(int s=0;s<R;++s) {
                int value=e.center[s], r=(value%d+d)%d;
                e.second[r]+=int64_t(base_weights[s])*value*value;
                if(s) e.classes[r]|=1<<(s-1);
            }
            for(int r=1;r<d;++r) e.moment_key+=U(e.second[r])<<(20*(r-1));
        }
        if(d<=64) {
            e.room.resize(d);
            for(int s=1;s<R;++s) e.room[(e.center[s]%d+d)%d]+=base_weights[s];
        }
    }
    map<int,int> profile(U code, const Odd& o) const {
        U mask=code>>R;
        auto profile=top_profile(describe(mask).center,o);
        for(int j=0;j<t;++j) if(!changed[j]) profile[row_value(mask,j)]+=2*weights[j];
        return profile;
    }
    int contribution(const Even& e,int s,int value) const {
        int gap=abs(value-e.center[s]);
        if(gap%d || size_t(gap/d)>=shift_size[s].size() || !shift_size[s][gap/d]) return 0;
        return base_weights[s]*(gap?1:2);
    }
    bool bin_possible(const Even& a,const Even& b,int value,int deficit) const {
        // Each row can contribute zero or this one positive amount. Ignore
        // dependencies between values and between rows, which only enlarges
        // the attainable set. Complement the negative choices for a subset sum.
        array<int,2*R> amounts;
        int count=0,negative=0,positive=0,unit=0;
        for(int s=1;s<R;++s) {
            int x=contribution(a,s,value), y=contribution(b,s,value);
            if(x) { amounts[count++]=x; unit=gcd(unit,x); negative+=x; }
            if(y) { amounts[count++]=y; unit=gcd(unit,y); positive+=y; }
        }
        int target=min(negative+deficit,positive-deficit);
        if(target<=0) return target==0;
        if(!unit || target%unit) return false;
        target/=unit;
        if(target>=2048) return true;
        array<U,32> bits{1};
        int high=0;
        for(int i=0;i<count;++i) {
            int step=amounts[i]/unit;
            if(step>target) continue;
            high=min(high+step,target);
            int words=step/64, shift=step%64;
            for(int j=high/64;j>=words;--j) {
                U add=bits[j-words]<<shift;
                if(j>words && shift) add |= bits[j-words-1]>>(64-shift);
                bits[j]|=add;
            }
            if(bits[target/64]>>(target%64) & 1) return true;
        }
        return false;
    }
    void check_bin_filter() const {
        // Known realizable signed differences must pass the pruning test.
        int trial=0;
        for(const auto& group:odd_groups) if(group.size()>1) {
            Even a{},b{};
            map<int,int> differences;
            for(int s=1;s<R;++s) {
                a.center[s]=d*((s+trial)%5)-matrix[s][trial%R];
                b.center[s]=d*((2*s+trial)%5)+matrix[s][(trial+1)%R];
                for(int sign:{-1,1}) {
                    differences[a.center[s]+sign*group.front().shift[s]]-=base_weights[s];
                    differences[b.center[s]+sign*group.back().shift[s]]+=base_weights[s];
                }
            }
            for(auto [value,delta]:differences) {
                if(!bin_possible(a,b,value,delta))
                    throw runtime_error("single-value feasibility test rejected a realizable difference");
                if(!delta) continue;
                Masks hits;
                hits.fill(~U(0));
                U mask=delta>0?group.back().mask:group.front().mask;
                if(!require_hit(delta>0?b:a,value,hits) || !(hits[mask/64]>>(mask%64)&1))
                    throw runtime_error("support filter rejected a contributing odd mask");
                if(delta>0) a.counts.push_back({value,delta/2});
                else b.counts.push_back({value,-delta/2});
            }
            // Adding these nonnegative unaffected multiplicities creates an
            // exactly equal pair of full histograms, exercising every bound.
            describe_bounds(a); describe_bounds(b);
            if(!second_by_mask.empty() && second_key(a,group.front())!=second_key(b,group.back()))
                throw runtime_error("residue moment key rejected equal synthetic histograms");
            Masks odd_a,odd_b;
            if(!compatible(a,b) || !possible_odd_masks(a,b,odd_a,odd_b))
                throw runtime_error("cross-even pruning rejected equal synthetic histograms");
            if(use_moments) {
                make_upper(a); make_upper(b);
                if(!constrain_shifts(a,b,odd_a) || !constrain_shifts(b,a,odd_b))
                    throw runtime_error("shift bound rejected equal synthetic histograms");
            }
            if(!(odd_a[group.front().mask/64]>>(group.front().mask%64)&1) ||
               !(odd_b[group.back().mask/64]>>(group.back().mask%64)&1))
                throw runtime_error("true odd mask lost in synthetic test");
            ++trial;
        }
    }
    bool compatible(const Even& a,const Even& b) const {
        if(use_moments) for(int r=0;r<d;++r) {
            int64_t gap=a.second[r]-b.second[r];
            if(gap%(d*d) || !second_match(a.classes[r],b.classes[r],gap/(d*d))) return false;
        }
        size_t i=0,j=0;
        int missing=0;
        array<int,64> excess_a{},excess_b{};
        while(i<a.counts.size() || j<b.counts.size()) {
            int x=i<a.counts.size() ? a.counts[i].first:n;
            int y=j<b.counts.size() ? b.counts[j].first:n;
            int value=min(x,y);
            int freq_a=x==value ? a.counts[i++].second:0;
            int freq_b=y==value ? b.counts[j++].second:0;
            int delta=freq_a-freq_b;
            if(delta) {
                missing+=max(0,delta);
                if(missing>n/(2*d)-1) return false;
                if(d<=64) {
                    int r=(value%d+d)%d;
                    excess_a[r]+=max(0,delta);
                    excess_b[r]+=max(0,-delta);
                    if(excess_a[r]>b.room[r] || excess_b[r]>a.room[r]) return false;
                }
                if(!bin_possible(a,b,value,2*delta)) return false;
            }
        }
        return true;
    }
    bool require_hit(const Even& e,int value,Masks& allowed) const {
        Masks possible{};
        for(int s=1;s<R;++s) {
            int gap=abs(value-e.center[s]);
            if(gap%d || size_t(gap/d)>=shift_masks[s].size()) continue;
            const auto& hits=shift_masks[s][gap/d];
            for(size_t k=0;k<possible.size();++k) possible[k]|=hits[k];
        }
        U any=0;
        for(size_t k=0;k<possible.size();++k) {
            allowed[k]&=possible[k];
            any|=allowed[k];
        }
        return any!=0;
    }
    void make_upper(Even& e) const {
        if(!e.upper.empty()) return;
        e.upper.resize(2*n+1);
        for(auto [v,w]:e.counts) e.upper[n+v]=2*w;
        for(int s=1;s<R;++s) for(int gap:gaps[s]) {
            e.upper[n+e.center[s]+d*gap]+=base_weights[s];
            e.upper[n+e.center[s]-d*gap]+=base_weights[s];
        }
    }
    int unchanged_at(const Even& e,int v) const {
        auto it=lower_bound(e.counts.begin(),e.counts.end(),pair<int,int>{v,0});
        return it!=e.counts.end() && it->first==v ? 2*it->second:0;
    }
    bool constrain_shifts(const Even& a,const Even& b,Masks& allowed) const {
        for(int s:heavy) {
            Masks choices{};
            size_t viable=0;
            for(int gap:gaps[s]) {
                int x=a.center[s]+d*gap,y=a.center[s]-d*gap;
                int w=base_weights[s]*(gap?1:2);
                if(unchanged_at(a,x)+w>b.upper[n+x] || unchanged_at(a,y)+w>b.upper[n+y]) continue;
                ++viable;
                const auto& masks=shift_masks[s][gap];
                for(size_t k=0;k<choices.size();++k) choices[k]|=masks[k];
            }
            if(!viable) return false;
            if(viable==gaps[s].size()) continue;
            U any=0;
            for(size_t k=0;k<choices.size();++k) { allowed[k]&=choices[k]; any|=allowed[k]; }
            if(!any) return false;
        }
        return true;
    }
    bool possible_odd_masks(const Even& a,const Even& b,Masks& odd_a,Masks& odd_b) const {
        odd_a.fill(~U(0)); odd_b.fill(~U(0));
        size_t i=0,j=0;
        while(i<a.counts.size() || j<b.counts.size()) {
            int x=i<a.counts.size()?a.counts[i].first:n;
            int y=j<b.counts.size()?b.counts[j].first:n;
            int value=min(x,y);
            int delta=(x==value?a.counts[i++].second:0)-(y==value?b.counts[j++].second:0);
            if(delta>0 && !require_hit(b,value,odd_b)) return false;
            if(delta<0 && !require_hit(a,value,odd_a)) return false;
        }
        return true;
    }
    void check_full(vector<Entry>& full) {
        cross_graphs+=full.size();
        retain_possible_ties(full,512);
        sort(full.begin(),full.end());
        for(size_t i=0;i<full.size();++i)
            for(size_t j=i+1;j<full.size() && full[i].key==full[j].key;++j) {
                U a=full[i].mask, b=full[j].mask;
                if((a>>R)==(b>>R)) continue;
                ++ties;
                if(profile(a,*odd_lookup[a&(odd_count-1)])==profile(b,*odd_lookup[b&(odd_count-1)]))
                    witness(a>>R,a&(odd_count-1),b>>R,b&(odd_count-1));
            }
    }
    U second_key(const Even& e,const Odd& o) const {
        U canonical=(o.mask&1)?(odd_count-1)^o.mask:o.mask;
        U correction=0;
        for(int r=1;r<d;++r)
            correction+=U(second_by_mask[e.classes[r]][canonical/2])<<(20*(r-1));
        return mix(e.moment_key+U(d*d)*correction+mix(o.shift[0]/d));
    }
    void refine_moments(vector<Entry>& keys,const vector<Even>& evens) {
        moment_keys+=keys.size();
        retain_possible_ties(keys,512);
        sort(keys.begin(),keys.end());
        vector<Entry> full;
        for(size_t i=0,j;i<keys.size();i=j) {
            j=i+1;
            bool other=false;
            while(j<keys.size() && keys[j].key==keys[i].key) {
                other|=(keys[j].mask>>R)!=(keys[i].mask>>R);
                ++j;
            }
            if(!other) continue;
            for(size_t k=i;k<j;++k) {
                const auto& e=evens[keys[k].mask>>R];
                U mask=keys[k].mask&(odd_count-1);
                full.push_back({e.unchanged_key+top_key(e.center,*odd_lookup[mask]),(e.mask<<R)|mask});
            }
        }
        check_full(full);
    }
    void compare_group(const vector<Entry>& bucket, size_t begin,size_t end) {
        vector<Even> evens;
        bool prune=R>=9 && end-begin<=256;
        if(!prune) unfiltered_even+=end-begin;
        bool moments=!second_by_mask.empty();
        for(size_t i=begin;i<end;++i) evens.push_back(describe(bucket[i].mask,prune || moments));
        repeated_even+=evens.size();
        if(prune) {
            vector<bool> keep(evens.size());
            for(size_t i=0;i<evens.size();++i) for(size_t j=i+1;j<evens.size();++j) {
                if(!compatible(evens[i],evens[j])) continue;
                Masks odd_i,odd_j;
                if(!possible_odd_masks(evens[i],evens[j],odd_i,odd_j)) continue;
                if(use_moments) {
                    make_upper(evens[i]); make_upper(evens[j]);
                    if(!constrain_shifts(evens[i],evens[j],odd_i) ||
                       !constrain_shifts(evens[j],evens[i],odd_j)) continue;
                }
                keep[i]=keep[j]=true;
                for(size_t k=0;k<odd_i.size();++k) {
                    evens[i].allowed[k]|=odd_i[k];
                    evens[j].allowed[k]|=odd_j[k];
                }
            }
            vector<Even> possible;
            for(size_t i=0;i<evens.size();++i) if(keep[i]) possible.push_back(move(evens[i]));
            if(possible.empty()) return;
            evens=move(possible);
        }
        eligible_even+=evens.size();
        vector<Entry> full;
        auto emit=[&](size_t index,const Odd& o) {
            const auto& e=evens[index];
            if(moments) full.push_back({second_key(e,o),(U(index)<<R)|o.mask});
            else full.push_back({e.unchanged_key+top_key(e.center,o),(e.mask<<R)|o.mask});
        };
        auto compare=[&] {
            if(moments) refine_moments(full,evens);
            else check_full(full);
        };
        if(prune) {
            for(size_t i=0;i<evens.size();++i) for(size_t k=0;k<evens[i].allowed.size();++k) {
                U bits=evens[i].allowed[k]&0x5555555555555555ULL;
                while(bits) {
                    U mask=64*k+__builtin_ctzll(bits);
                    bits&=bits-1;
                    const Odd& o=*odd_lookup[mask];
                    emit(i,o);
                }
            }
            compare();
            return;
        }
        for(const auto& group:odd_groups) {
            if(group.empty() || (group.front().mask&1)) continue;
            full.clear();
            for(size_t i=0;i<evens.size();++i) for(const auto& o:group) emit(i,o);
            compare();
        }
    }
    void cross_even(int first_degree,int degree_limit) {
        int half=n/2;
        vector<vector<Part>> left(half),right(half);
        halves(0,middle,t-1,0,Row(t),cols,left);
        halves(middle,t-1,t-1,0,Row(t),cols,right);
        for(const auto& group:left) for(const auto& part:group) low[part.mask]=&part.values;
        for(const auto& group:right) for(const auto& part:group) high[part.mask>>middle]=&part.values;
        vector<U> key_table(n+1);
        for(int v=-half;v<=half;++v) {
            int residue=(v%d+d)%d;
            key_table[half+v]=mix(residue)+U(v)*mix(d+residue);
        }
        vector<Entry> bucket;
        for(int degree=first_degree;degree<=degree_limit;++degree) {
            bucket.clear();
            for(int a=0;a<=degree;++a)
                for(const auto& x:left[a]) for(const auto& y:right[degree-a]) {
                    U h=0;
                    for(int j=0;j<t;++j)
                        h+=U(weights[j])*key_table[half+x.values[j]+y.values[j]];
                    bucket.push_back({h,x.mask|y.mask});
                }
            visited+=bucket.size();
            retain_possible_ties(bucket);
            sort(bucket.begin(),bucket.end());
            for(size_t i=0,j;i<bucket.size();i=j) {
                j=i+1;
                while(j<bucket.size() && bucket[i].key==bucket[j].key) ++j;
                if(j>i+1) compare_group(bucket,i,j);
            }
            int report_interval=(t>=36 && R>=9)?16:64;
            if(n>=1600 && (degree+1)%report_interval==0)
                cerr<<"split "<<n<<" even degree through "<<degree
                    <<" visited="<<visited<<" repeated="<<repeated_even<<" eligible="<<eligible_even
                    <<" unfiltered="<<unfiltered_even<<" moments="<<moment_keys<<" full_keys="<<cross_graphs<<endl;
        }
    }
};
template<int R> void run_split(int n,int d,int t,int first_degree,int degree_limit,int fixed) {
    SplitSearch<R> search(n,d,t);
    typename SplitSearch<R>::BaseRow digits{};
    if(fixed) {
        search.screen_fixed_pairs();
        search.fixed_even(1,{},digits);
        cerr<<"split "<<n<<" fixed-centre comparison complete"<<endl;
    }
    cout<<"fixed "<<search.fixed_centers<<endl;
    search.cross_even(first_degree,degree_limit);
    cout<<"cross "<<search.visited<<" "<<search.repeated_even<<" "<<search.eligible_even<<" "
        <<search.cross_graphs<<" "<<search.ties<<endl;
}
int main() {
    int n,d,t,rank,first_degree,degree_limit,fixed;
    cin>>n>>d>>t>>rank>>first_degree>>degree_limit>>fixed;
    switch(rank) {
        case 6: run_split<6>(n,d,t,first_degree,degree_limit,fixed); break;
        case 8: run_split<8>(n,d,t,first_degree,degree_limit,fixed); break;
        case 9: run_split<9>(n,d,t,first_degree,degree_limit,fixed); break;
        case 10: run_split<10>(n,d,t,first_degree,degree_limit,fixed); break;
        case 12: run_split<12>(n,d,t,first_degree,degree_limit,fixed); break;
        default: throw runtime_error("unsupported rank");
    }
}
"""


def even_odd_search(n, exe, first_degree=0, degree_limit=None, fixed=True):
    start = monotonic()
    if n % 4 or len(divisors(n)) > 64:
        raise ValueError("unsupported order for the even/odd engine")
    d = (n & -n)//2
    m = n//(2*d)
    half = n//2
    ds = divisors(half)
    base = divisors(m)
    if len(base) not in (6, 8, 9, 10, 12):
        raise ValueError("unsupported number of odd-part divisors")
    weights = [phi(half//g) for g in ds]
    cols = [[ramanujan(t, g) for g in ds] for t in ds[1:]]
    special = [ds.index(half//s) for s in base]
    matrix = [[ramanujan(t, m//s) for t in base] for s in base]
    # Cross-check the exceptional-class formula with the original divisor
    # formula on empty, complete, disconnected and mixed symbols.
    from random import Random
    rng = Random(n)
    all_even = (1 << (len(ds)-1))-1
    odd_count = 1 << len(base)
    test_masks = [(0,0), (all_even,odd_count-1), (all_even,0), (0,odd_count-1)]
    test_masks += [(rng.randrange(all_even+1),rng.randrange(odd_count)) for _ in range(32)]
    full_divisors = divisors(n)
    raw = {t: [ramanujan(t,g) for g in full_divisors] for t in full_divisors[1:]}
    for emask, omask in test_masks:
        even = [i for i in range(len(cols)) if emask>>i & 1]
        odd = [i for i in range(len(base)) if omask>>i & 1]
        picked = [ds[i+1] for i in even] + [2*d*base[i] for i in odd]
        direct = Counter()
        for j,g in enumerate(full_divisors):
            direct[sum(raw[t][j] for t in picked)] += phi(n//g)
        y = [sum(cols[i][j] for i in even) for j in range(len(ds))]
        split = Counter()
        for j,w in enumerate(weights):
            if j not in special:
                split[y[j]] += 2*w
        for s,j in enumerate(special):
            shift = d*sum(matrix[s][i] for i in odd)
            split[y[j]+shift] += weights[j]
            split[y[j]-shift] += weights[j]
        if direct != split:
            raise ArithmeticError(("incorrect even/odd split", n, emask, omask))
    middle_degree = (half-1)//2
    degree_limit = middle_degree if degree_limit is None else min(degree_limit, middle_degree)
    if not 0 <= first_degree <= degree_limit:
        raise ValueError("empty or invalid even degree interval")
    data = [n, d, len(ds), len(base), first_degree, degree_limit, int(fixed),
            *weights, *ds[1:], *(x for col in cols for x in col),
            *base, *map(phi, base), *special, *(x for row in matrix for x in row)]
    run = subprocess.run([exe], input=" ".join(map(str, data)), text=True, stdout=subprocess.PIPE)
    if run.returncode:
        witness = next((line.split() for line in run.stdout.splitlines()
                        if line.startswith("WITNESS ")), None)
        if witness:
            _, order, e1, o1, e2, o2 = witness
            def divisor_set(e, o):
                orders = {t for i, t in enumerate(ds[1:]) if int(e)>>i & 1}
                orders.update(2*d*t for i,t in enumerate(base) if int(o)>>i & 1)
                return {n//t for t in orders}
            left, right = divisor_set(e1,o1), divisor_set(e2,o2)
            def direct(symbol):
                return Counter(sum(ramanujan(n//t,k) for t in symbol) for k in range(n))
            if int(order) != n or left == right or direct(left) != direct(right):
                raise ArithmeticError("independent witness check failed")
            raise RuntimeError(("WITNESS", n, sorted(left), sorted(right)))
        raise RuntimeError((n, run.returncode, run.stdout))
    center_count, cross = [line.split() for line in run.stdout.splitlines()]
    visited, repeated, eligible, graphs, ties = map(int, cross[1:])
    expected = [1] + [0]*degree_limit
    for t in ds[1:]:
        w = phi(t)
        for k in range(degree_limit, w-1, -1):
            expected[k] += expected[k-w]
    if int(center_count[1]) != fixed*(d+1)**(len(base)-1) or visited != sum(expected[first_degree:]):
        raise ArithmeticError("incomplete even/odd run")
    covered = 2*visited*odd_count if fixed else "distinct-even comparisons only"
    print(f"split {n} centers={center_count[1]} first_degree={first_degree} degree_limit={degree_limit} "
          f"even={visited} repeated={repeated} eligible={eligible} cross_graphs={graphs} ties={ties} represented={covered} "
          f"elapsed={monotonic()-start:.2f}s", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=["range", "sparse", "decoder", "trades", "split"], default="range")
    parser.add_argument("--end", type=int, default=839)
    parser.add_argument("--start", type=int, default=2)
    parser.add_argument("--max-divisors", type=int, default=32)
    parser.add_argument("--min-divisors", type=int, default=1)
    parser.add_argument("--split-orders", nargs="+", type=int, default=[420, 540, 1680, 2160])
    parser.add_argument("--min-even-degree", type=int, default=0)
    parser.add_argument("--max-even-degree", type=int)
    parser.add_argument("--distinct-even-only", action="store_true")
    args = parser.parse_args()
    start = monotonic()
    if args.mode == "range":
        search((n, len(divisors(n))-1) for n in range(args.start, args.end+1)
               if not known(n) and args.min_divisors <= len(divisors(n)) <= args.max_divisors)
    elif args.mode == "split":
        exe = engine(SPLIT, "even_odd")
        for n in args.split_orders:
            even_odd_search(n, exe, args.min_even_degree, args.max_even_degree, not args.distinct_even_only)
    elif args.mode == "trades":
        for n in (840, 1260, 1440, 1680, 2160, 2520, 5040, 7560, 15120, 27720, 55440, 83160):
            trade_search(n)
            short_permutations(n)
    elif args.mode == "sparse":
        search((n, 5) for n in (1260,1680,2160,2520,5040,7560))
    else:
        check_decoder()
    print(f"Elapsed {monotonic()-start:.2f}s")


if __name__ == "__main__":
    main()
