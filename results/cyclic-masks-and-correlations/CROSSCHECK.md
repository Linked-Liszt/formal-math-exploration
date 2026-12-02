# Referee verdict — confirmed with corrections

Reviewed 2026-11-29. **All five cyclic ADS exclusions, the sixth-power sparse circular trace bound along the stated family, and the complete period-32 histogram pass review.** The material correction concerns the suggested record at (54,27). Gordon's Figure 1 already contains an exclusion with 13 shifts at the rarer level. Grünbaum–Moore explicitly printed a qualifying pair in 1995, sixteen years before the date attributed to Deng–Moody. The public claims I would support are as follows.

| Result | Public claim supported by this review |
|---|---|
| Cyclic ADS | Exact computational searches exclude the five specified cells. They are the first five timeouts in the order of Gordon's v3 figure by period and then weight up to complement. I found no earlier resolution of these five. |
| Circular traces | Two fixed six-gap permutations give a worst-case lower bound of Ω((N/log N)⁶) for six-one circular strings along N = 6m+24. This improves the exponent in the explicit ITCS 2026 lower bound and matches its constant-sparse upper exponent up to logarithms. Grünbaum–Moore already print a qualifying pair in §6 (1995), later used by Deng–Moody. |
| Homometry | For binary subsets of Z/32 modulo translations and reflections, the largest number of bracelets with one directed Patterson profile is 24. Exactly two profiles attain this at each of weights 12 and 20. The histogram is independently reproducible. Priority for its first tabulation is undetermined. |

## A. What Gordon searched

For a k-subset D of the cyclic group of order v, put C(s) = #{(a,b) in D² : a−b = s}. Gordon counts **nonzero residues** having the lower value with t. The other v−1−t residues have value λ+1. His figure annotates exclusions with the smaller of those two multiplicities. Writing k(k−1) = (v−1)λ+r gives r high shifts in all five cases. I get the following directly from ordered-pair counting. [Gordon, definitions and §IV](https://arxiv.org/html/2408.16721v3#S4)

| v | k | λ | t, low | r, high |
|---|---|---|---|---|
| 54 | 21 | 7 | 4 | 49 |
| 54 | 27 | 13 | 40 | 13 |
| 55 | 24 | 10 | 42 | 12 |
| 55 | 25 | 11 | 48 | 6 |
| 55 | 26 | 12 | 52 | 2 |

I decoded the rectangle immediately following each indexed hatch-pattern definition in the v3 figure, using the labeled row and column spacing. There are 94. The first six cells in row order are (54,21), (54,27), (55,24), (55,25), (55,26), (56,20). The caption identifies hatching as a timed-out exhaustive search, white numbered cells as exclusions and dark filled cells as existence results. Hatching alone supplies a historical search status. The sentence naming (61,30) addresses a separate odd-period, half-density question. Complementation sends every C(s) to v−2k+C(s), preserving the two multiplicities, and justifies displaying k≤v/2. [Gordon, Fig. 1 and surrounding text](https://arxiv.org/html/2408.16721v3#S4.F1)

**Correction to the README's rare-shift comparison.** Gordon's §IV prose does give 12. His white cell at **(58,17)** is visibly numbered **13** (SVG label S4.F1.pic1.152). Indeed 17·16 = 57·4+44, so 13 shifts have value 4 and 44 have value 5. The new (54,27) ties an exclusion in the same figure. Remove the suggestion of a record. [Figure and prose, pp. 5–6](https://arxiv.org/pdf/2408.16721#page=6)

I checked arXiv's version history, Gordon's publications and repository listings, ELEDIA's small 1D construction table, Machina's actual parameter list, subsequent references and searches by tuple, title, cyclic ADS, periodic sequences, nonexistence, erratum and Lean. V3 is the latest arXiv version found. Gordon lists the journal article in *IEEE Trans. Inform. Theory* 71 (2025), 5737–5743. I could verify its bibliographic record, but the publisher did not expose its typeset figure for comparison. The figure statements here therefore specify v3. The ELEDIA list skips the two periods, the Machina list of subsequent dashed-cell witnesses begins at v=57, and the La Jolla listings distinguish other types of difference set. Terauchi's 2026 order-54 determinant audit reports weight 29 (complement 25) and screens weight-27 lifts by determinant. Its screen and surviving alternating sums do not exhaust the ADS question as stated. I found no later table, correction or 2025–26 paper deciding these five parameters. This is a dated literature finding. [Version history](https://arxiv.org/abs/2408.16721) · [Gordon's publications and repository listings](https://dmgordon.org/publications/) · [ELEDIA](https://www.eledia.org/eledia-unitn/1d-almost-difference-sets-with-n/) · [Machina](https://lean.up.railway.app/) · [Terauchi's experiment ledger](https://raw.githubusercontent.com/ruu413/aletheia-54/main/EXPERIMENTS.md)

### The cover at 54

Use CRT coordinates (parity, residue modulo 27). A translation by 27 exchanges the rows while preserving their second coordinates. Let a≥b be their weights and j the number of even nonzero low shifts. Expanding the square of the alternating sum gives (a−b)² = k−(λ+1)+t−2j. The antipodal count is even and hence high in both cases. Even nonzero residues come in opposite pairs, making j even. For k=21 the square is 17−2j with j in {0,2,4}, forcing j=4 and (a,b)=(12,9). For k=27 the square is 53−2j, with even j between 14 and 26. Its square values give (14,13), (15,12), (16,11).

Even shifts compare the two within-row profiles at the same lag. Their sum over the 13 positive lag representatives is binom(a,2)+binom(b,2), fixing how many labels are low. The submitted solver tries every placement. Every affine change of the coordinate mod 27 on the first row extends to both rows at 54, by lifting the multiplier to an odd unit and the translation to an even shift. Consequently the first row can be reduced by the whole affine group. The second row requires **all relative translations** after its necklace representative is chosen. The code restores them, including when a row is periodic. It then checks both directions of the cross term for each h from 0 through 13. This tests every odd shift since the cross sum is unchanged by negation. For a viable profile the packed subtraction is digitwise exact. An individual count of 16 in the weight-16 row would force invariance under a nontrivial period of order divisible by three, contradicting its weight. The final lag tests remove false matches from any packed borrow. Multipliers here permute candidates. The search never requires a solution to be fixed by a nonidentity multiplier.

### Independent exclusion at (54,21,7,4)

I wrote [integer54.cpp](crosscheck/integer54.cpp) using an exact integer subset-sum join. The submission joins even-lag profile targets in one program and enumerates binary null spaces in another. My join uses neither. Fix the nine-site row B. Enumerate all eight further sites besides 0 recursively, marking the affine images of each new B which contain 0. Every orbit has such an image. For each image, a unit and a site of B sent to 0 suffice to enumerate all such transformations. This yields 9,708 classes. The other row A is unrestricted.

All odd overlaps must be eight. For site i of A assign the vector with coordinates B(i+h)+B(i−h), for h=0,…,13, and one final coordinate 1. The required sum is (8,…,8,12). Split the 27 possible sites into 13 and 14. Generate all subset sums on each side and join exact complements, retaining every mask at a repeated key. Base 32 is injective even on the **combined** sums, since the first 14 columns of counts are bounded by 18 per coordinate and the weight by 27. A final direct 54-bit check demands exactly four sevens and 49 eights. Each of four stripes covered 2,427 B representatives.

| Stripe | Exact integer matches taken to the final test | ADS |
|---|---:|---:|
| 0 | 37,888 | 0 |
| 1 | 559,979 | 0 |
| 2 | 204,596 | 0 |
| 3 | 5,560,638 | 0 |
| **All** | **6,363,101** | **0** |

These are conditional candidate counts with a fixed representative of B. No division by a stabilizer enters the exclusion.

### The cover at 55

H is the set of high residues. As H=−H, it selects respectively 6, 3 or 1 of the 27 opposite pairs. Taking its least unit image leaves 14,880, 153 and 3 orbits. Translating a mask preserves H. Reducing FF* modulo 2 gives the reciprocal polynomial P whose coefficient at zero is k mod 2 and whose remaining bits are the required overlaps mod 2. In characteristic two all 55 roots are simple. Doubling partitions them into the trivial root, one orbit each of sizes 4 and 10, and two inverse primitive orbits of size 20. Inversion on each small orbit is Frobenius, explaining why the code's small-block norm cannot encounter one zero factor and one nonzero factor. The field power table verifies all nonzero elements and its period before use.

An even-parity length-5 or length-11 block repeated to length 55 supplies precisely its own nontrivial orbit. Repetition to length 55 has odd multiplicity at the matching characters. The small blocks are enumerated, checked against the folded target, and reduced to rotation representatives. A single CRT translation realizes both normalizations while preserving H. It also moves the primitive evaluations, which is safe because the loop still tries every u,w with uw=T for T=P(z). For T≠0 there are 2²⁰−1 choices. For T=0 there are 2(2²⁰−1)+1. Inverse Fourier summation over an orbit is the field trace at each site. The two trace masks are reflected for inverse characters and combined by XOR with the small blocks and trivial component. The 55 unit impulses test this reconstruction on a basis. The final population and 27 integer lag tests suffice by inverse symmetry. The ancillary multiplier-fixed trial in ads55_sym.cpp supplies no part of this completeness argument.

There is an additional check on the zero case. Reciprocity would make both primitive orbits of P vanish if T=0. Its array in CRT coordinates would then be a sum modulo 2 of a row bit and a column bit, constant term absorbed. In these three cases P equals H or its complement, so H would also have this form. A choice of a marked rows and b marked columns has weight 11a+5b−2ab. Complementing both selectors preserves the array, so one can take 0≤a≤2. With 0≤b≤11 none of the weights 12, 6 or 2 occurs. The zero branch is therefore unnecessary on the five headline cells. For an executable test I injected the identically zero target at 55, kept the generator, and replaced its ADS acceptance predicate with an observer. The expected preimages have zero trivial and small coordinates and primitive product zero. The observer confirmed exactly 2,097,151 distinct masks and checked every lag parity on every mask. See [controls.py](crosscheck/controls.py).

### Replay and falsification tests

Starting from an empty referee scratch directory, I compiled the submitted C++ and ran all 32 period-54 and 69 period-55 chunks. Their output matched ads.log byte for byte. The separate parity54 search matched its rank counts and 314,834,944 kernel-vector total. I audited its pivot reduction, free-vector basis, Gray traversal, and final wraparound test. This replay also matched every line of census.txt, including the example masks. The fast Python checker passed separately. Its log checks establish bookkeeping; the exhaustion evidence comes from executing the generators and auditing their covers.

I used the same search paths on previously colored cells of Figure 1. At period 55, I extended only the CLI weight allow-list in a scratch copy for controls outside the supplied list. For every positive result I independently counted all ordered differences, including multiplicities. At period 54, the within-row pair sum and the total odd count leave only majority-row sizes 5 and 7 at the two negative controls. At period 55 each negative control has three candidate high-pattern orbits and all three were exhausted.

| Period | Known existence, recovered | Known empty, reproduced |
|---|---|---|
| 54 | k=25 | k=8,11 |
| 55 | k=2,3,4,21 | k=8,11 |

For example, the k=21 positive control at **55** returned {2,3,6,8,9,13,16,17,18,22,25,27,28,30,33,34,35,46,48,50,54}. The production solver also round-tripped all 55 impulses. My independent exclusion implementation covers the full (54,21) cell. For (54,27) and the three period-55 exclusions my verification consists of the mathematical cover, code audit, controls and fresh full replay.

## B. The trace bound and its antecedents

In the circular deletion channel, each bit is deleted independently and the retained word is randomly rotated. Recovery is up to rotation, so a reflection can serve as the second input. The paper's order d statistic sums a degree-d monomial over rotations. A repeated offset supplies a repeated factor. The reflection y(j)=x(−j) permutes the six values, and the unique 4 forces any identifying rotation to have shift zero, contradicted by the entries at index one. I independently summed the 462 commutative monomials through degree five over each orbit. All agree. The author's ordered-tuple verifier also passes and gives 51,278 versus 51,038 for the offset pattern (0,0,0,0,0,1). I gave that verifier the deliberately wrong permutation (1,4,0,2,5,6). It rejected it already at (0,1). [ITCS 2026, §§1.1–1.2 and 5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.30/LIPIcs.ITCS.2026.30.html)

The paper proof of the collision also checks out. Subtracting 3 leaves a real first harmonic with frequencies ±1 on the six-cycle. With at most five factors a surviving signed frequency sum divisible by six must be zero. Every surviving term has the same number of positive and negative frequencies. Conjugating the amplitude leaves each such coefficient unchanged even with the offsets held fixed.

For Lemma 33 take its n=m, k=6, z=5 and fixed deletion probability 0<p<1. Each full word has six ones and 6m+18 zeros. Any rotation of the binary word taking it to the other must map a one to a one and hence rotate the gap sequence. The lemma gives Ω((m/log m)⁶) independent traces at success 2/3. The substitution N=6m+24 gives the claimed bound on that length progression. The paper exhibits an order-four pair giving exponent five and gives exponent six as a constant-sparse upper bound. I tested its printed 12-entry pair as well. The fifth-order statistic with offsets (0,0,0,1,1) is 375 for the first sequence and 387 for its entrywise complement. Thus the explicit lower exponent improves even though its statistical transfer theorem is exactly the existing one. [Lemma 33 and the authors' example](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.30/LIPIcs.ITCS.2026.30.html)

Two typographical pitfalls in using the source deserve mention. As printed, Lemma 32 has a reversed small-sample testing implication (equal laws already contradict the displayed inequality); the last paragraph of Lemma 33 also drops the square from its Hellinger estimate. The preceding display bounds **squared** Hellinger distance by O((log m/m)⁶). Passing through the channel deleting ones contracts it. For affinity ρ=Σ√(PQ) one has H²=2(1−ρ) in the paper's sum convention. After t traces, TV≤√(1−ρ²ᵗ)≤√(t H²), by Cauchy–Schwarz and 1−ρ²ᵗ≤2t(1−ρ). A 2/3-success test needs TV≥1/3. This gives the stated lower bound with the square and inequality in their correct places. In Lemma 30's intermediate power sum the lower summation limit should likewise stay at xⱼ+1 as in its defining set S; this preserves the polynomial degree argument. I used the published typical-trace likelihood estimate, rather than formalizing the channel analysis. [Lemmas 30–33](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.30/LIPIcs.ITCS.2026.30.html)

**Attribution correction.** The specific small numerical vectors in this submission differ from the published coefficient vectors. On p. 494 of Deng–Moody the exact identity is a product Pᵢ(X)=Qᵢ(X)·(3X+1). Expanding the two Q factors gives (5,10,12,9,4,2) and (4,9,12,10,5,2). They are related by j↦4−j, have their unique maximum at index 2, are distinct, and passed the same independent 462-monomial test. The P factors reduced modulo X⁶−1 give the displayed (5.1) weights, which have different multisets. One may say **a qualifying permutation pair is implicit in §5**. More importantly, Grünbaum–Moore, §6, p. 317, explicitly expand **these same two Q polynomials**, identify them as reversals, and state their equality through order five before multiplying by 1+3X. Thus even the permutation-qualified collision was explicit in 1995. The defensible contribution is the channel corollary and its short checked witness. In the small submitted example one can see the connection directly: the 1995 general factor (X+1)(X²+X+1) multiplied by (X²−2X+4) has ascending coefficients (4,6,5,2,0,1). Deng–Moody has a 2009 preprint and a 2012 journal issue. My search by paper, subsequent citations, fifth-order circular statistics, sparse circular trace bounds and phase lattices located no earlier explicit application claiming this exponent for six-one strings. The 2026 phase-lattice manuscript studies the degree of separation. I attach no absolute priority claim to the channel corollary. [Deng–Moody, §5](https://doi.org/10.4153/CMB-2011-106-5) · [Preprint record](https://arxiv.org/abs/0904.4552) · [Grünbaum–Moore, 1995](https://doi.org/10.1107/S0108767394009827) · [ITCS preprint history](https://arxiv.org/abs/2512.02412) · [Phase-lattice manuscript](https://hexagonmath.org/2611.00241v1)

## C. Independent census and priority

I recounted **every** weight through 16 using [gaps32.cpp](crosscheck/gaps32.cpp). It generates positive compositions of 32 into k clockwise gaps, beginning with a largest gap, and retains exactly the lexicographically greatest gap word among rotations and reversals. This is complete because every occupied set of positive weight has such a word. Each ordered composition is generated once, so a tied maximum caused by a stabilizer contributes only once. Weight zero is explicit. For each bracelet I enumerated all unordered pairs of occupied sites and grouped their 16-component Lee-distance histograms. This differs from generating binary necklaces and grouping packed rotate-and-popcount keys. At distances 1 through 15 the unordered count equals the directed count at the positive lag. The directed antipodal count is twice its unordered count.

All 17 rows agreed bin for bin. The two maximal fibers have 24 bracelets each at k=12. Complementing gives two more at k=20 and determines all omitted weights by C'(h)=32−2k+C(h). Summing the independent bins gives 67,159,050 bracelets and 9,056,996 profiles of multiplicity at least two, counting k=16 once. As a comparison with published mathematics, the coefficient of x³² in Erickson–Jones Theorem 4.4 is 42+12=54, with zero contribution from the triple term. The independent weight-five row has precisely 54 doubletons. The original generator's strict ordering, checked rotation minimality, reflection comparison, Burnside totals and injective 5-bit-per-lag key also support its stated upper bound. [Erickson–Jones, Theorem 4.4](https://arxiv.org/html/2412.08997v2#S4)

I searched for 32-TET/32-tone Z-related tuplets, homometric multiplets, periodic Patterson enumerations, the maximum 24, OEIS and subsequent music-theory work. Jedrzejewski–Johnson publish small-modulus counts and cite Wild's unpublished seminar work whose title ends at 31 tones. Importantly, Mandereau et al. **already report a computation at 32**, as part of their reconstruction-index table through 37. The value R(32)=4 concerns separation by higher decks up to reflection. It does not supply the weight-by-fiber-size histogram. A claim to be the first to compute cyclic homometry at period 32 would be too broad. I could inspect the 2024 multiplet chapter's abstract and references, but not its complete tables or Wild's original data. Zhao specifies Z/12 in the abstract. The period-32 histogram's priority remains unresolved. In the crystallographic literature Grünbaum–Moore §2 review Patterson's cyclotomic sets and earlier work of Buerger, Chieh and Iglesias. Their weighted cyclic reconstruction result concerns correlations of higher order. [Jedrzejewski–Johnson](https://arxiv.org/abs/1304.6608) · [Mandereau et al., Prop. 4.8](https://doi.org/10.1080/17459737.2011.608820) · [Jedrzejewski 2024](https://link.springer.com/chapter/10.1007/978-3-031-60638-0_6) · [Zhao 2024](https://link.springer.com/chapter/10.1007/978-3-031-60638-0_10) · [Grünbaum–Moore](https://doi.org/10.1107/S0108767394009827)

One correction to the associated lead FRC-05 is relevant to reproducing the census. The OEIS fixed-weight **all-bracelet** total is A052307. A180472 counts only bracelets without a reflection symmetry. The submitted verification code correctly uses the full dihedral Burnside average, independently of either entry. I found no matching full OEIS homometry histogram. [A052307](https://oeis.org/A052307) · [A180472](https://oeis.org/A180472)

## Lean scope and reproduction

I rechecked the standalone file with the pinned toolchain. The line references below refer to [Check.lean](Check.lean).

| Lines | Audit |
|---|---|
| 1–16 | Concrete Nat entries on Fin 6. Fin addition wraps. The shift product includes every lag, the fold sums six origins, and the Boolean tree tests the current prefix and every one-step extension. |
| 18–32 | The soundness induction handles length zero and peels the final element of an arbitrary list, giving the correct prefix/append order and a smaller length bound. |
| 34–48 | Kernel reduction proves the depth-five check. The other two statements test the reflection identity and give a mismatching coordinate for every shift. Inversion on Fin 6 is bijective, so the reflection identity supplies the permutation hypothesis on paper. |
| 50–66 | The 24 masks agree with the weight-12 example. corr counts the correct lag including zero. move maps each occupied bit by j↦h±j mod 32. Distinct inputs map to distinct exponents, so adding powers cannot introduce carries. |
| 68–83 | Length, Nodup and the explicit 32-bit bound validate the encoding. The profile statement covers all lags. The disjunction in distinct_bracelets allows stabilizers and excludes every image equal to another listed mask. These prove a lower bound of 24 on the maximum. |

All six axiom printouts were subsets of propext, Classical.choice and Quot.sound. The file contains no admissions or native decision axiom. The upper census bound, ADS exclusions and statistical transfer lie outside its theorem statements. One minor documentation ambiguity is that census.txt includes example masks only through weight 16. For larger weights the lower row supplies counts directly, but the actual higher-weight examples require bitwise complementation within 32 bits (and recanonicalization if least masks are desired).

The commands below run from the repository root. Use a fresh scratch path for the submitted replay. In my runs the four integer-search stripe counts above and every numeric census row are reproducible with the included referee programs.

```sh
set -e
r=results/cyclic-masks-and-correlations
s=.scratch/cyclic-masks-and-correlations/referee-recheck
mkdir -p "$s"
lean/capped.sh -m 6G python3 -B "$r/replay.py" --scratch "$s/fresh"
lean/capped.sh -m 6G python3 -B "$r/verify.py"
lean/capped.sh -m 6G python3 -B "$r/crosscheck/controls.py" "$s/controls"
lean/capped.sh -m 6G g++ -O3 -march=native -std=c++20 "$r/crosscheck/integer54.cpp" -o "$s/integer54"
for i in 0 1 2 3; do
    lean/capped.sh -m 6G "$s/integer54" "$i" 4 > "$s/stripe-$i.txt"
done
lean/capped.sh -m 6G g++ -O3 -std=c++20 "$r/crosscheck/gaps32.cpp" -o "$s/gaps32"
for k in {0..16}; do
    lean/capped.sh -m 6G "$s/gaps32" "$k" > "$s/weight-$k.txt"
    diff <(rg "^$k " "$r/census.txt") "$s/weight-$k.txt"
done
(cd lean && ./capped.sh -m 12G lake env lean "../$r/Check.lean")
```
