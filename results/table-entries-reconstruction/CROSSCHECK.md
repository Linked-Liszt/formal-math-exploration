# Referee report

**Verdict: confirmed with corrections.** Independent exhaustive computations give all eight proposed numerical entries. The correction concerns the ruler lead’s account of the previous upper bound. The four Lean theorems certify concrete witnesses. The finite counts and exclusions have independent executable checks.

| Lead | Grade | Statement suitable for public use |
|---|---|---|
| TBL-02 | Confirmed | In Table 2 of Ma–Zhong–Zhang, **s(11) = s(12) = 5**. The multiset of standardized five-position subsequences determines every permutation at either length. Four positions admit collisions. |
| TBL-01 | Confirmed | **A401047(30..33) = 28467, 44292, 60956, 92461.** These count unordered pairs of incongruent integer sets of the given diameter with identical ordinary distance multisets, taking each set up to translation and reflection. |
| TBL-03 | Confirmed with corrections | **A395265(20) = 56.** Twenty integer marks can realize each positive difference at most five times in span 56, and every smaller span is impossible. |
| TBL-09 | Confirmed | **A383345(23) = 36348568007040.** This many labelled 23-by-2 binary grids are uniquely determined by their ordered row and column run clues. |

These extend the cited tables **as checked on 2026-11-29**. I checked the three OEIS b-files directly, the published permutation table, the revised ruler preprint, its linked code table, and Felgenhauer’s own rectangular table. Searches by identifier, paper title, parameters, proposed numbers, errata, and reconstruction terminology found no earlier matching target entry or correction. The related Gouveia–Lehtonen work concerns partial decks, and Gupta’s modular-constructions paper concerns upper bounds. I found no matching entry in the local AI-results catalogue or Lean project. These checks establish what the cited tables list. They cannot certify worldwide priority. [Partial decks](https://run.unl.pt/server/api/core/bitstreams/aff60e67-3e23-46c2-96d9-49398546c33a/content) · [Modular constructions](https://arxiv.org/html/2607.07931v2)

## 1. Permutations

The paper defines a card by choosing positions in increasing order and ranking their values. Repeated cards contribute separately. The objects being distinguished are individual permutations, including reverses, complements and inverses as separate objects when different. The journal table gives 1, 2, 3, 4, 4, 4, 4, 5, 5, 5 for lengths 1–10, then intervals [5,8], [5,9]. Table 1 uses a different, binary alphabet. I found no OEIS identifier for this particular threshold. [Ma, Zhong and Zhang, Advances in Mathematics of Communications 21, 95–106, Table 2](https://www.aimsciences.org/article/doi/10.3934/amc.2025044)

**Audit of the submitted reduction.** Mark one of the k selected points. Once its four quadrant occupancies on the card are fixed, its contribution depends only on the standardized card. In the full permutation, if the available quadrant sizes are A, B, C, D, the number of ways of obtaining occupancies a, b, c, d is the product of four binomial coefficients. The program combines these counts modulo 2⁶⁴. It can therefore sort by a single necessary invariant. At prefix length i, if unused value v has zero-based unused rank j, exactly v−j earlier entries are smaller. The other three quadrant sizes follow by subtraction. Choosing v fixes j inversions with the suffix, whose internal inversion count is between zero and the number of its position pairs. Recursing on each unused choice in this range visits precisely the permutations in the requested slice.

Summing inversions over cards counts each original inversion exactly binom(n−2,k−2) times for k≥2. Slicing by inversions is thus sound. At k=1 the submitted program combines all slices. Ties in a slice go to a full pattern histogram. Its successive digits count larger predecessors and uniquely specify insertion ranks in successively larger prefixes. An accidental modular tie only costs extra work. I rebuilt the submitted program and obtained zero tied records in all 56 slices for n=11 and all 67 for n=12.

**Brute-force controls.** I lexicographically enumerated the permutations and accumulated whole histograms by visiting position subsets and ranking actual values against sorted selected values. The table gives *non-singleton histogram classes / unordered equal-histogram pairs*. For example, at (7,3) the 760 pairs occupy 696 classes. They are different counts.

| n | k=3 | k=4 | k=5 | Least reconstructing k |
|---:|---:|---:|---:|---:|
| 7 | 696 / 760 | 0 / 0 | 0 / 0 | 4 |
| 8 | 7208 / 10220 | 2 / 2 | 0 / 0 | 5 |
| 9 | 81690 / 180252 | 18 / 18 | 0 / 0 | 5 |

I compared literal marked-card sums with prefix-quadrant sums and literal inversion totals with their extension factor on every permutation at these nine parameter choices. I checked the digit encoding for every standardized pattern and compared every submitted slice’s population and pair count against literal grouping. Deleting one point in all ways from every k-card reproduces (n−k+1) copies of the literal (k−1)-deck. For permutations ending in the maximum I also checked the full histogram against the prefix k-deck plus the lifted prefix (k−1)-deck. The literal census reproduces all ten published thresholds, including 160 colliding four-deck classes at length ten. [Literal checks](crosscheck/small_decks.cpp) · [Submitted-code comparison](crosscheck/compare.py)

**Independent exhaustive upper bound, including n=12.** I used a different family of invariants. In zero-based coordinates take

    Σ_j P(j, p[j]) + Σ_{i<j, p[i]>p[j]} Q(j, p[j], p[i]),

with fixed integer coefficients reduced modulo 2⁶⁴, total degree at most four in P and three in Q. Each monomial counts ordered choices of auxiliary points. For example, j counts points before the distinguished point and p[j] counts points below it. Repeated choices and coincidences with distinguished points are allowed. Sorting the distinct points by position shows that membership of each such choice depends only on their relative order. A point term uses at most five points and an inversion term uses at most two plus three. Thus every term is a linear combination of pattern counts of lengths at most five. The five-deck determines each smaller r-deck by counting its occurrences inside all five-cards and dividing by binom(n−r,5−r). The same argument makes the auxiliary slice number Σ j·p[j] modulo 16 a deck invariant.

Choose which values occupy the first floor(n/2) positions, then independently permute the two halves. An inversion term ending in the right half needs only the *set* of earlier left values. Both the score and the slice can therefore be assembled from precomputed half records. Every permutation has a unique left set and unique pair of half orders. Sorting the 16 slices separately yielded **39,916,800** records at n=11 and **479,001,600** at n=12. Neither run had even one pair tied on the composite key. This checks both target lengths independently, with no assumption on hash collision probability and no need to expand every five-deck. [Independent moment enumeration](crosscheck/moments.cpp)

For the lower bound I checked 13026475 and 20315746 with the successive new maxima appended to each word. At each target length they are distinct permutations with equal four-decks and different five-decks. The smaller-deck identity also rules out k<4. [Independent witness checks](crosscheck/controls.py)

## 2. Homometric sets

A401047 has offset zero. It counts eleven zeros at diameters 0–10, followed at 11–29 by 2, 6, 12, 16, 37, 55, 106, 160, 288, 424, 740, 987, 1753, 2570, 4199, 5775, 9079, 12920, 20211. Normalize each nonempty set to endpoints 0 and n, identify it with its own reversal, and take unordered pairs of different resulting classes. A profile of multiplicity m contributes binom(m,2). The published diameter-26 example includes a four-class profile contributing six. Ordinary positive lags retain all multiplicities. The numerical table is an OEIS contribution by Mantovanelli with extensions by Irvine. Rosenblatt–Seymour gives the structural background. [The structure of homometric sets](https://doi.org/10.1137/0603035) [OEIS definition and examples](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A401/A401047.seq) · [Current b-file](https://oeis.org/A401047/b401047.txt)

The independent counter uses the eight outer bits at each end. Read each byte inward, including its occupied endpoint. Keep the smaller outer byte on the left. When the two bytes match, keep the smaller of the middle word and its reversal. This selects exactly one member of each reflection orbit. Lags n−7 through n depend only on the outer bytes. Bucket by these **lag counts** so comparable sets with different outer bytes still meet. Within each bucket sort by the first ten exact lag counts, packed in six bits apiece. Compare every remaining lag on each tied pair. This covers the full vector without the submitted polynomial-product filter or its cardinality slices. The number of representatives independently equals (2^(n−1)+2^floor(n/2))/2 by reversal fixed points. [Exact-lag census](crosscheck/distances.cpp)

| Diameter | Reflection classes | Unordered pairs |
|---:|---:|---:|
| 26 | 16,781,312 | 5,775 |
| 27 | 33,558,528 | 9,079 |
| 28 | 67,117,056 | 12,920 |
| 29 | 134,225,920 | 20,211 |
| 30 | 268,451,840 | **28,467** |
| 31 | 536,887,296 | **44,292** |
| 32 | 1,073,774,592 | **60,956** |
| 33 | 2,147,516,416 | **92,461** |

For diameters below 16 I used literal sorted distance lists. The independent enumeration matches every previous OEIS term. At 26 I also tallied later matches per representative, recovering 5,769 two-class fibers and one four-class fiber. This checks the pair convention inside a fiber of size greater than two. In the submitted algorithm, equal profiles force equal weight and equal evaluations of the Laurent autocorrelation after a common shift. Unsigned product wraparound can introduce ties and preserves all true matches. Its final comparison tests every lag. I independently obtained the same fifteen distances for the two six-point examples, checked both normalized orientations for inequivalence, and broke equality by replacing mark 5 by 6 in the second set. [Replay and earlier terms](crosscheck/recount.py) · [Witness controls](crosscheck/controls.py)

## 3. Twenty-mark 5-Golomb rulers

For each positive d, count pairs with y−x=d. The count at −d is identical. The constraint is an upper bound of five, permits absent differences, and is invariant under translation and reflection. A395265 starts at one mark. The entries through nineteen marks are 0, 1, 2, 3, 4, 5, 7, 9, 11, 14, 16, 20, 23, 27, 31, 35, 40, 45, 50. The linked b-file ends there. [OEIS entry](https://oeis.org/A395265) · [b-file](https://oeis.org/A395265/b395265.txt) · [Authors’ code table](https://github.com/thebigoh/GolombRuler)

**Literature correction.** Gupta–O’Bryant’s Table 1 indexes the column by b=n−g. Its entry 73 is **G(3,18)** at b=15. G(3,20) would use b=17 and is blank. The lead’s derivation of 73 is erroneous. From the same cell one can derive 75 by appending two successive maxima to an 18-mark 3-ruler of span 73. Each addition introduces at most one new pair per positive lag. The lead’s lower bound 51 does follow by removing an endpoint and using G(5,19)=50. Lemma 6 of the paper gives only 5+2·15−2=33 here. The LM-ruler lower bound in §5.1 has different hypotheses. The 55 lower bound below follows by a separate argument. [Definition 1, Table 1 and Lemma 6, November revision](https://arxiv.org/html/2605.14229v2) · [Independent confirmation of the table indices in Gupta’s comparison, §7.2](https://arxiv.org/html/2607.07931v2)

**Cover through 54.** Order the twenty marks. The 70 pairs of index separation at most four have total distance at least 5(1+⋯+14)=525. In the sum of these distances each interior gap has coefficient at most ten. At either end the first three gap coefficients fall short of ten by 6, 3 and 1. Gaps have length at least one, so the sum is at most 10D−20. Consequently D≥55. Ruling out *exact* endpoints 0 and 55 below completes the cover. Excluding an exact diameter alone would require this separate smaller-span argument, whereas infeasibility inside a bounding interval would already cover its subintervals.

**Independent exclusion at 55.** I used ordinary integer arrays for the marks and lag multiplicities, with no table of smaller optima. Fix indices 0 and 19 at 0 and D. Choose indices 18 and 17 first, then 1 through 16 in increasing order. For each index try every integer leaving enough distinct positions between it and all previously fixed indices. This covers every one of the binom(54,18) interior choices before pruning, including both orientations. Reject a sixth occurrence immediately.

For the additional pruning test, call index separations 1–3 “near”. There are 54 near pairs. The near distance sum is 6D−Σ Lᵢgᵢ, where the only nonzero gap losses Lᵢ are 3,1 at each end, and gᵢ are gap lengths. At most five occurrences per lag implies Σ over all pairs of (11−d)₊ ≤ 5(10+⋯+1)=275. Expanding each near d around 11 gives a lower bound of 54·11−275=319 **plus** the near excesses (d−11)₊ and the far deficits (11−d)₊. Hence those excesses and deficits together with Σ Lᵢ(gᵢ−1) may consume at most 6D−319−8, just **3** at D=55. Each term is charged once, when both endpoints become known. All charges are nonnegative. My search shares this proved inequality with the submission, but uses a different order, representation, and coordinate bounds. It visited **12,628,159** recursive states at 55, with **zero** solutions. [Independent exclusion](crosscheck/ruler.cpp)

At 56 my search also found a different witness, with marks **0, 1, 2, 3, 8, 11, 15, 18, 21, 23, 27, 32, 34, 38, 42, 43, 50, 52, 55, 56**. I verified the submitted witness separately by forming all 190 positive differences. Changing its mark 8 to 4 creates six pairs at each of lags 1, 2 and 3. I checked the published optima through 19 against the source, without independently optimizing all nineteen sizes. The twenty-mark exclusion is independent of them. [Difference checks](crosscheck/controls.py)

## 4. Width-two nonograms

The clue of each line is the ordered list of lengths of maximal filled runs. At width two the row clue determines the row weight. A grid and its column swap or reversal count separately whenever they are different uniquely solvable grids. In a singleton fiber the counts of unique grids and unique clue vectors agree. Felgenhauer’s results page gives both rectangular tables through area 44. Its height-22 width-two cell and the last entry in the OEIS b-file agree. At width two, counting empty cells in the row clues also determines the same three weight classes. [Felgenhauer’s table and method](https://int-e.eu/nono/) · [A383345 definition](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A383/A383345.seq) · [b-file](https://oeis.org/A383345/b383345.txt)

**Independent transfer calculation.** For j from 1 to n classify the j-th occupied cell in a column as absent, run start, or run continuation. These classifications determine the run lengths exactly. For each j build a finite-state comparator on two column strings. On each side count down to its j-th one, remember the preceding bit, and freeze its classification when reached. Intersect all n comparator languages. The resulting four-way diagram reads a pair of bits per row and tests complete column-clue equality.

Use two copies of that diagram. For each original row x, transfer over every alternative row y of the same weight. Multiply compatibility across columns by requiring both transitions to succeed. Add path counts for the different y, saturating at two throughout. Each complete alternative has exactly one path. Thus the terminal value per original word distinguishes one from multiple solutions, regardless of the size of an ambiguous fiber. Count original words with value one. This computation includes the original as an alternative and uses neither the submitted backlog bounds nor its distinct-alternative flag. [Independent transfer implementation](crosscheck/nonograms.cpp)

The outputs at heights 0–22 were 1, 4, 14, 52, 210, 816, 3206, 12536, 48962, 191226, 746456, 2913544, 11371040, 44376798, 173181564, 675834086, 2637392942, 10292179494, 40164144690, 156736057740, 611644171812, 2386868430698, 9314465669046, matching every published term. At height 23 I counted **36,348,568,007,040** singleton grids and hence **34,020,176,170,624** ambiguous grids among 4²³. I also enumerated literal clue fibers through height eight. The two diagonal 2-by-2 grids share a clue vector and contribute zero singleton grids. [Literal controls](crosscheck/controls.py)

The submitted queue proof is consistent with this result. A lagging column must emit each queued event in order. Each queued start requires an empty separator unless the lagging side already ends in zero before the first start. At most one opposing event can be matched in a row. The backlog is bounded by both elapsed and remaining rows, hence by eleven at the target height. The signed sentinel and memo fields fit. In the universal-suffix shortcut, “previous rows coincide” means the **immediately preceding row symbols** agree and both queues are empty. Earlier rows may differ. The code tests the needed condition.

## Lean audit and reproduction

I ran the unmodified standalone file from the pinned Lean workspace under the 12 GiB cap. All four declarations printed exactly `propext`, `Classical.choice`, and `Quot.sound`. I also compiled a scratch copy with the 8→4 ruler mutation. The kernel decision procedure rejected the theorem at line 60 as false. [Check.lean](Check.lean)

| Lines | What was checked |
|---:|---|
| 1–12 | Mathlib import and namespace. Strictly smaller values define zero-based rank. Fixed-length sublists preserve position order and multiplicity. The two length-eight seeds have the same appended range of maxima. |
| 14–31 | The pattern list covers the tested four-cards. The lemma proves list permutation by counts for every possible pattern. Its coverage hypotheses make unlisted patterns have zero occurrences on both sides. |
| 33–44 | Sorting each concrete word yields exactly the appropriate range. Inequality excludes a self-pair. List permutation of cards enforces multiplicity. The options change resource limits. The two theorems prove the lower witnesses at 11 and 12. |
| 46–54 | The two support lists are sorted, duplicate-free, and normalized at 0 and 30. Reversing the second list and subtracting from 30 gives its reflected increasing list. Positive-lag counts are equal through 30. All larger counts vanish from the displayed endpoints. Lag zero also compares cardinalities. |
| 56–60 | Strict increase, length, endpoints and the positive-lag bound through 56 give the feasible ruler. Larger positive differences cannot occur. |
| 62–66 | Four axiom reports and namespace closure. The formal scope ends at these concrete propositions. |

From the repository root, run the following commands sequentially. The referee drivers compile into on-disk scratch and checkpoint completed numerical rows by executable digest. The numerical checks use standard-library Python and G++ with C++17 support. The fourth uses the existing Lean installation.

```bash
r=results/table-entries-reconstruction
lean/capped.sh -m 6G python3 -B "$r/crosscheck/controls.py"
lean/capped.sh -m 6G python3 -B "$r/crosscheck/compare.py"
lean/capped.sh -m 6G python3 -B "$r/crosscheck/recount.py"
(cd lean && ./capped.sh -m 12G lake env lean ../results/table-entries-reconstruction/Check.lean)
```

The submitted replay driver checks the earlier table controls, but its final target rows for homometry and nonograms are printed rather than asserted equal to the README values. Likewise the ruler driver prints the first feasible target span. Referees using the submitted shell driver should compare those outputs. The independent driver asserts the proposed values. The README’s “independent run” with a fresh replay tag means a fresh evaluation of the same implementation. The separate algorithms above supply the independent mathematical checks.
