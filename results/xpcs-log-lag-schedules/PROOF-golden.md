# The sharp bin ratio for sparse frame schedules

Let M(N,r) be the maximum number of distinct bins occupied by positive differences of N distinct real times. Let F(N,r) require occupancy of every bin starting from zero through F−1. Bins are [τ₀rᵏ,τ₀rᵏ⁺¹), k ∈ ℤ. Use τ₀=1 by changing units. N≥2 throughout. Write φ=(1+√5)/2.

**Theorem.** For r≥φ, M=F=2N−3. The same equalities hold for integer frame slots and τ₀=1. For every 1<r<φ, M(4,r)=6, and M(N,r)≥2N−2 for every N≥4. Thus φ is the exact universal threshold for the distinct-bin bound. The upper bound also holds for *any N-point metric space*, and the line already realizes equality. The dyadic metric-space result is due to Pálvölgyi (2013), answering Ostrovskii. His result implies the range r≥2 by a metric power transform. The proof here reaches below 2. [Prior theorem and construction](https://mathoverflow.net/questions/137941/the-number-of-relevant-scales-for-a-finite-metric-space/137976).

## Why the upper bound holds

Choose one edge (frame pair) from each occupied bin. List them by increasing bin index, starting at rank 1. Write L for the lower edge of a selected bin. Its representative has length in [L,rL). Consecutive occupied lower edges grow by at least r, even across skipped bins.

Use rank 1 twice. Form one list of ranks 1,2,4,6,… and another of ranks 1,3,5,7,… . In either list each edge is longer than **the sum of all its predecessors**. For the second edge the first length is strictly below its lower edge. Inductively, if the preceding sum is <L just before an edge in [L,rL), the sum after including it is <(1+r)L ≤ r²L. The next selected lower edge is at least r²L. This is the only place φ enters. The strict upper bin endpoint handles r=φ.

In a cycle, the longest edge is at most the sum of the others by the triangle inequality. Thus each list forms a forest on N vertices and contains at most N−1 edges. Between the lists every representative occurs once except rank 1, which occurs twice. Hence M+1≤2(N−1). This also proves the bound in every metric space, without any embedding. More generally put h=min{j≥1 : rʲ≥1+r}. Distribute ranks 2,3,… cyclically among h lists, each starting with rank 1. The same induction gives

    M(N,r) ≤ min{N(N−1)/2, 1+h(N−2)}.

**Lean certificate.** `GoldenLag.goldenBinBound` directly quantifies over finite sets of real timestamps and integer indices with the above half-open zpow inequalities. It uses r+1≤r*r. The more general `orderedBinBound` permits unaligned lower edges. The Lean proof uses a line-specific equivalent counting argument: collapse the interval of the first selected lag to one point. The finite set loses at least one point; each other distance decreases by at most that interval's length. At step i all previous losses together are smaller than the selected length, so that contraction still merges two different points. N such contractions of a nonempty N-point set are impossible. The metric-space forest argument above is on paper.

## Construction, including integer slots

The real schedule is 0,1,r²,r⁴,…,r^(2N−4). For integer slots take the **ceilings** of the nonzero entries. Indeed for u=r^(2j), j≥1, u−u/r≥r²−r≥1. Also ru−u≥1. Therefore

    u ≤ ceil(u) < ru,          u/r ≤ ceil(u)−1 < u.

Use the two fixed anchors 0 and 1. The new frame covers bins 2j and 2j−1, including at φ; the represented even bins are disjoint, so all frames are distinct. The frame 1 already covered bin 0. Lean proves the inequalities in `GoldenLag.ceilingHits` and the all-N construction, including its cardinality, integer coordinates and prefix coverage, in `GoldenLag.integerSchedule`. At φ the integer schedule begins 0,1,3,7,18,47,… . At r=2 it is exactly 0,1,4,16,… . No rounding tolerance or unspecified log phase is needed.

## All equality cases for r≥φ

There are continuous families. Here is a constructive parametrization generating **all** of them; it also separates shape parameters from choices of bin index. Fix two labelled spanning trees T,U on the N frames, sharing just one edge e (for N=2 both consist of e). Order T as e,t₁,…,t_(N−2) and U as e,u₁,…,u_(N−2). Choose any strictly increasing integer indices k₁,…,k_(2N−3). Assign those bins to e,t₁,u₁,t₂,u₂,… in that order. For prefix maximizers use kᵢ=i−1.

Orient the edges of T arbitrarily. For each edge t of T choose its positive length ℓₜ in its assigned half-open interval. Set the root time to zero and obtain every other time by signed summation along the tree. For each edge u of U other than e, choose a sign and impose **two linear inequalities** on the ℓₜ: the signed T-path sum between the endpoints of u must lie in its assigned interval. Discard coincident vertices. Every point of these explicit half-open polyhedra gives an extremizer, with an arbitrary common translation. Conversely choose representatives in any extremizer. The two forests in the proof each have exactly N−1 edges, so they are spanning trees and give exactly these parameters. Bin tests for all the other frame pairs are unnecessary. The parametrization can duplicate schedules. For example both (0,1,4,16) and (0,3,4,16) hit bins 0–4. No rigid equality shape or arbitrary dilation symmetry is implied.

For the original r≥2 proof there is a second, recursive equality test. At a largest gap use its notation M,D,k_g. Take as candidates k_g and all k>k_g with M<rᵏ≤D. Both children of size at least two must themselves attain equality, their occupied bin sets must be disjoint, and the candidate set must contain exactly three bins **all** hit by cross lags and missing internally. With a singleton child the other child must attain equality and exactly two candidates must be hit and missing internally. The two-point leaf is unrestricted. These conditions are necessary and sufficient because the union count has precisely the child overlap and the unfilled candidates as losses. Ties in the gap may be broken arbitrarily. This test uses τ₀=1.

## Every smaller ratio fails already on four points

Specify consecutive gaps a,b,c. The six lengths in the constructions below are a,b,a+b,c,b+c,a+b+c in increasing order. Write ρ for the unique root >1 of r³=r²+1. The function r²(r−1) is strictly increasing and 1<ρ<φ.

* For 1<r≤ρ use a=1, b=1/(r−1), c=r(1+b). Among the first five lengths, each ratio to its predecessor is at least r. Indeed b≥r since r≤φ, (1+b)/b=r, c/(1+b)=r, and (b+c)/c=1+1/r²≥r. Divide all times by the total diameter. The last length now lies exactly at 1 and the fifth strictly below it; the other four separations survive every grid phase. This proves six distinct bins.
* For ρ<r<φ use b=r², a=r³−r², c=r⁴. Then 1<a<r, b=r², a+b=r³, c=r⁴, r⁴<b+c<r⁵ and r⁵<a+b+c<r⁶. Here a<r and the lower bound for the diameter follow from r²<1+r. The strict upper bound for b+c is equivalent to r³>r²+1, which also implies r³>r+1 for the final upper bound. Multiply all three gaps by a common factor just below 1. In sequence the six lengths are now in bins 0 through 5. For an explicit factor take the midpoint of 1 and maxᵢ rⁱ/dᵢ, with the six unscaled lengths dᵢ numbered from zero.

Lean checks both regimes in `GoldenLag.belowGolden`: it produces positive gaps, a bin scale and six strictly increasing integer indices for their six differences. In the first regime its gaps are the ones above multiplied by r−1; the bin scale is the diameter. In the second it changes the bin scale instead of rescaling times. There are only six pairs. For N>4 translate the current schedule to start at 0 with diameter D, then append rᵐ so large that r^(m−1)>D and rᵐ−D≥r^(m−1). The two distances from the new frame to the old ends occupy the two fresh bins m−1,m. Repetition gives the stated violation at every N≥4. Starting with two points gives M(3,r)=3 for every r>1. For *distinct* bins, unrestricted integer slots at fixed τ₀=1 have the same maximum as the reals for every r: first dilate slightly so all finitely many lags are strictly inside their original bins, then dilate by a sufficiently large integer **power of r** and round each timestamp to the nearest integer. Rounding perturbs any lag by at most one, while all margins grow without bound. The bin indices shift together; this last argument does not preserve a prefix starting at zero.

For each fixed N, the pair-count bound is attained sufficiently near 1. Take 1,2,4,…,2^(N−1). The 2-adic valuation of a difference gives its smaller endpoint exponent and its odd part gives the exponent separation. Thus the positive integer differences are all distinct and ≤D=2^(N−1)−1. For N≥3 their ratios in increasing order are at least D/(D−1); every 1<r≤D/(D−1) separates them regardless of grid phase.

## A finite exact formula at the remaining ratios

For readers needing a specific ratio, the following finite maximum determines M on the line for every N,r. It is an enumeration formula; the bounds on its runtime grow very rapidly. It supplies witnesses and avoids an assumed finite diameter. For real r the formula uses comparisons of finite integer combinations of powers of r, effective for rational or real algebraic inputs.

For each K=1,…,N(N−1)/2 consider K distinct labelled edges on ordered vertices and a descending list of K distinct bin indices, normalized to start at 0 by scaling. Assign one edge to each index. For each assigned pair i<j impose rᵏ≤xⱼ−xᵢ<rᵏ⁺¹, and require xᵢ<xᵢ₊₁. These are difference constraints. Accept exactly when every simple directed cycle has positive total upper weight, or zero total weight with no strict arc. To see sufficiency, lower all strict upper weights by a common small ε>0, keeping every simple cycle nonnegative; shortest-path potentials from a super-source then satisfy all bounds. Necessity follows by summation. The largest accepted K is M.

**Finite representatives for skipped bins.** Process indices downward, retaining a current block of consecutive *choices* (integer gaps between them can exceed 1). Express the current block relative to its top, at lower edges 1,…,rᵉ with e≤0 the last exponent. Let δ>0 be the smallest nonzero absolute value among sums of at most N signed bin endpoints from that block, allowing repetitions. This finite list contains 1. Choose the least integer J≥1 with Nr^(e−J+1)<δ. Branch on the next exponent gap 1,…,J. A gap <J continues the block, and gap J represents **every gap ≥J** and starts a new block at the next index. Each branch has finite width and depth ≤K.

Indeed the sign of any simple cycle with nonzero contribution from this block is determined by that contribution once all lower endpoints lie below r^(e−J+1) or equal to it. There are at most N terms, whose total lower absolute contribution is strictly less than δ. A block contributing exactly zero can be removed from the sign test. Consequently the first nonzero block controls each cycle sign. Translating later blocks in exponent space only multiplies their internal contributions by positive factors; compressing a large inter-block gap to J preserves all signs, including zero, and preserves strict-arc flags. Repeat downward. Conversely every enumerated representative is an actual choice. This proves completeness for unbounded scales. For rational r, δ can be replaced by the reciprocal common denominator of the block endpoints. [all_scales.py](crosscheck/all_scales.py) implements this version, with exact difference-constraint feasibility. Marking any saturated gap as variable ≥J and taking the feasible timestamp polyhedra also gives all schedules for a maximizing type up to translation and index shift. This is a general-purpose formula, not a simple closed form for large N below φ.

For F the indices are prescribed, so the cycle test alone solves the problem at every ratio. For integer slots impose integer order gaps ≥1 and replace each interval [L,U) by [ceil L, ceil U−1]. For rational endpoints in the real problem use integer units: multiply by the common denominator and then by N+1; subtract one from each strict upper weight. A positive simple-cycle slack survives at most N such subtractions, while a zero cycle containing a strict arc becomes negative. This explains why exact integer arithmetic can exclude *all real schedules* with specified bins. [prefix.py](crosscheck/prefix.py) implements the search, successively tightening all-pairs path bounds and trying every distinct frame-pair assignment until a witness is found or all fail.

## Exact small cases

The unrestricted **distinct-bin** maximum M (also for unbounded integer timestamps) is as follows. Every row r≥φ follows from the theorem. For all ratios, M(2,r)=1, M(3,r)=3 and M(4,r) is 6 below φ and 5 from φ upwards.

| r | N=2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|
| 5/4 | 1 | 3 | 6 | 10 | 14 |
| 7/5 | 1 | 3 | 6 | 9 | 12 |
| 3/2 | 1 | 3 | 6 | 8 | 11 |
| 8/5 | 1 | 3 | 6 | 8 | 10 |
| φ or larger | 1 | 3 | 5 | 7 | 9 |

For the N=5,6 exclusions below φ we used an independent relaxation which permits arbitrary skipped bins. For chosen witnesses with lengths d₀,…,d_(K−1) in ascending rank, necessarily dⱼ > r^(j−i−1)dᵢ for **every** i<j. This follows directly from the two bin endpoints. Write each distance as a sum of consecutive positive frame gaps. Each proposed edge ordering gives homogeneous strict linear inequalities. Starting from the positive orthant, intersect their closures one at a time. A strict cut keeps a full-dimensional feasible cone exactly if some generating ray is strictly positive for that cut (perturb toward the interior if needed). A cut of a pointed polyhedral cone keeps its positive and zero rays, and introduces one new ray at every crossed two-dimensional face. Two rays span such a face precisely when no third ray satisfies every tight inequality they share. All operations use homogeneous integer coordinates and gcd reduction. Enumerate ordered edge subsets by descending length, removing containers of the chosen interval from later candidates. Containment would force a larger distance since all gaps are positive. This exhausts the enlarged feasible domain. A rejection is conclusive; a surviving cone alone supplies no bin witness.

[order_types.py](crosscheck/order_types.py) rejects the next value above each displayed optimum at N=5,6 (where that value is within the pair count). Positive lower witnesses come from the prefix computation below, except for N=3 at 5/4 where the bins need not be consecutive. As a second implementation at N=4, [distinct.py](crosscheck/distinct.py) clips a triangle of normalized gaps for all 720 permutations; tests at 5/4,7/5,3/2,8/5,13/8,7/4,2,5/2 leave respectively 10,10,4,4,0,0,0,0 full-dimensional orders. This test allows arbitrary scale and span.

The exact **consecutive-prefix** maximum F differs. Each tuple lists N=2,…,6. Below φ the rows were obtained by enumerating assignments to the actual grid. Positive cases return rational or integer timestamps; the search checks every larger K through the pair-count bound.

| r | Real timestamps | Integer slots, τ₀=1 |
|---|---|---|
| 5/4 | 1,2,6,10,14 | 1,1,1,1,1 |
| 7/5 | 1,3,6,9,12 | 1,1,1,1,1 |
| 3/2 | 1,3,6,8,11 | 1,3,6,8,11 |
| 8/5 | 1,3,6,8,10 | 1,3,5,7,9 |
| φ or larger | 1,3,5,7,9 | 1,3,5,7,9 |

For example at 7/5, bin 1 contains no integer. At N=3 on reals, F=3 iff 1+r<r³: the two smaller lags must fit in bins 0,1 and their sum in bin 2. Their attainable sums form [1+r,r+r²), which meets [r²,r³) exactly under this strict condition. Otherwise two bins are possible using gaps 1 and r. Such lattice and endpoint effects matter for a prescribed first bin.

The independent bounded-window check at fixed τ₀=1 anchors the first frame at 0. It exhausts all integer schedules of diameter ≤48 for N=2,…,5 and ≤28 for N=6 (48, 1128, 17296, 194580, 98280 schedules, respectively). Its maximum **distinct-bin** counts are:

| r | N=2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|
| 5/4 | 1 | 3 | 6 | 10 | 12 |
| 7/5 | 1 | 3 | 6 | 9 | 9 |
| 3/2 | 1 | 3 | 6 | 8 | 9 |
| 8/5 | 1 | 3 | 5 | 7 | 8 |
| 13/8 | 1 | 3 | 5 | 7 | 7 |
| 7/4 | 1 | 3 | 5 | 7 | 6 |
| 2 | 1 | 3 | 5 | 6 | 5 |
| 5/2 | 1 | 3 | 5 | 5 | 4 |

The smaller window in the last column can lower its optimum. No unbounded exclusion rests on that window.
