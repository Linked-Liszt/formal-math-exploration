**Overall verdict — confirmed with corrections.**

Independent referee, 2026-11-30. The explicit failures survive both the strict folded-lag count and the fixed-data symmetry test. The seven-site example on the prime square disproves weight uniqueness even on known sites. It leaves prime *period* in one dimension open. An open ambiguous region suffices to refute generic uniqueness. An open branch alone does not establish ambiguity outside a proper algebraic exceptional set.

| Claim | Verdict and scope |
|---|---|
| 1. Support threshold | Confirmed in both physical fields. Four is sharp in ranks two and three, and support failures exist at each larger exact cardinality. |
| 2. Small-support classification | Confirmed for physical genericity, using the reviewed abstract four-site certificates and fresh exact fibre tests. |
| 3. Odd-prime grids | Confirmed for the higher-rank restriction, including the stronger punctured-line examples. |
| 4. Census | Confirmed independently on the 3-by-3 grid. Larger-grid counts agree with the submitted table and sampled checks, subject to the coverage limits below. |
| 5. Random supports | Confirmed as a sufficient asymptotic bound at fixed dimension. Sharpness remains open here. |
| 6. Software and Lean | Verifier, nine tests and four kernel proofs pass. Reference classification loses coverage under factor reordering. |

### Fixed labels and the conjecture at source

Appendix E, equation (23) measures the entire indexed Hermitian autocorrelation. Equivalence is by a translation, global unit scalar (sign over the reals), and optional simultaneous inversion and conjugation. The source's displayed involution formula appears to omit the minus on the index, but its prose and ensuing support action specify reflection. The full affine group acts on experiments with transported labels. It is larger than the group's action on signals at fixed labels. The intrinsic group is written as the semidirect product of scalars times translations by the two-element involution group. Conjectures 27, 28 and 29 ask for the signal, the support against another mask with equal folded count, and the signal on prescribed sites. They concern finite abelian groups in general. None singles out an odd-prime grid. The earlier repository conjecture restricts the cyclic period itself to a prime. Extending that restriction to arbitrary dimension would be false. Seven sites refute 27 and 29 on a prime square. The two punctured masks refute 28 there as well. Checked 2026-11-30. [Bendory–Edidin, Appendix E](https://arxiv.org/html/2002.10081#A5) · [Cyclic predecessor](../sparse-periodic-threshold/README.md)

### Independent witness checks

[witness.py](crosscheck/witness.py) computes every directed lag from the sum, counts displacement vectors modulo simultaneous negation including zero, and checks intrinsic translations and inversions. Changing one occupied weight by one is a rejected control.

* On the 2 by 4 grid, both five-site masks have D=6. Symbolic reduction of all eight real lag identities uses the one quadratic equation for the new odd-pair difference. Its positive root equals 2 at the given positive seed. Continuity gives an open set of positive inputs with five positive rival weights. For complex inputs, direct real-coordinate Jacobians on both masks have rank eight at the common seed. Local submersions and the dense open full-mask loci give an open ambiguous region. Full enumeration of generator images and translations finds **four affine maps between the masks**. The map (r,c) ↦ (r+c+1 mod 2, c) even matches the displayed positive weights exactly. It relabels displacement (0,1) as (1,1). There are zero translation/inversion maps. A second equal-data positive pair in the referee script has different weight multisets, ruling out even weighted affine equivalence. Its masks still admit the same four affine maps. Thus the support counterexample depends on the published fixed-label convention.
* On the 5 by 5 grid, k=7 and D=8 on the same mask. In the cyclic polynomial algebra the reversed conjugate of the pair has the same squared Fourier modulus identically, verified with independent indeterminates for weights and conjugates. Division by the pair is valid away from its resultant zero set. Applying the ratio to both rows preserves every labelled intensity. For row weights (1,2,4,8,16) and pair (2,3) the exact output has a different magnitude multiset, ruling out even arbitrary site permutations with phase/conjugation. This one specialization excludes each possible equivalence generically by clearing denominators and also certifies generic full support.
* With one hole in each of rows 0,1,3, the (k,D) values are (18,25) at p=7 and (30,39) at p=11. Simultaneous reflection about each row mean has Fourier multiplier +1 at column DC and −1 elsewhere. The initial holes are collinear and the moved holes are not (determinant −1). Only the three distinguished lines contain more than three sites. This rules out even the full affine group. For both primes the determinants of the phase-to-hole derivative blocks are nonzero exactly in the cyclotomic field. Opposite phases give the real block, common phases give the additional imaginary block. The implicit function theorem continues all three exact zeros for every nearby input. For general p≥7, dividing the rows by sine or by one minus cosine leaves a degree-0,1,2 polynomial evaluation matrix at three distinct cosines, giving the same result.
* On the Klein triangle k=3 and D=4. Six physical coordinates give four real observations. The Jacobian has rank four at the submitted seed, hence at generic weights. Its local fibre has dimension two, while the phase orbit has dimension one and all position changes are finite. The explicit equal-data pair has different magnitude multisets and therefore survives even the full affine group.

### Classification and sharpness

For an aligned source and target based at zero, each point must map to itself or its negative. Opposite sign choices on a pair force at least one point to be self-inverse. This proves the folded-label isometry lemma without a cyclic-order assumption. Three distinct triangle labels identify the vertices up to such an isometry. With one involution, the two complex products determine all phases and leave a positive reciprocal rescaling on the two sides of their path. The generically nonzero real product on the third edge fixes that scale.

The two residual real tetrad comparisons in the reviewed abstract certificate require the same label to join two bisectors on the target and to occur twice at one source vertex. Distinct bisectors of distinct points have equal doubles. Their connecting label is an involution and hence cannot occur twice at a single vertex. The directed certificate's bisector and repeated-displacement filters apply whenever at most one involution label is occupied. For multiple involutions, partition by cosets of the two-torsion subgroup. One occupied coset gives either an ineligible plane or the independent simplex. In the 3+1 and 2+2 cases the involution edges generate a Klein plane H. If the outlying coset representative b has nonzero double in H, the two layers generate the eight-point group of exponent four. Otherwise the cross displacements in b+H and −b+H are disjoint, and the two-layer signed data can be compared in H × C₃. With six different edge labels, a rival uses all six edges and its involution components prescribe its layer partition. No assumption on the order of b beyond this separation is needed. For m=2k−1 the normalized physical map has source and target of equal dimension. On the projective stabilizer quotient its singular strata have codimension at least two for these tetrads. A path from an interior regular value to the exterior avoids their images and pairs up the regular inverse orbits. This gives an open set with ambiguity. For the Klein triple the dimension argument already suffices.

[small.py](crosscheck/small.py) enumerates all subsets up to translation/inversion by forming actual subsets first, then groups candidates by directed signature. It adapts the **previous independent referee's** homogeneous fibre calculation with product-group displacement tables and prime 65537. It imports no submission code or verdicts. Under full source rank, a smaller target cannot dominate the source image. Equal-size dominance forces equal irreducible image closures, hence equal directed signature even if a particular rival cancels a lag. The independent bilinear calculation includes the complex conjugate factors as independent variables. A nonzero Jacobian minor certifies generic rank. On shared images, source normals annihilate the rival derivative. On the corresponding left and right kernels, proportional-data linear equations and rank-one minors bound the number of projective solutions. Specialized homogeneous Hilbert functions give upper bounds on generic ones on the corresponding pivot charts. I counted distinct permutations for real stabilizers and also the conjugating actions for complex ones. The only deficient-rank small source was the Klein triangle, for which three distinct edges force the rival mask. Equal-dimension exceptions used rank and the parity proof above.

| Group | Eligible labelled subsets | Positive known-weight certificates across both fields after intrinsic reduction | Complex exception shapes | Ordered cross tests across both fields |
|---|---:|---:|---:|---:|
| C₂³ | 112 | 14 | 14 | 0 |
| C₂ × C₄ | 96 | 12 | 4 | 4 |
| C₃² | 198 | 28 | 0 | 180 |
| C₄² | 2,208 | 150 | 10 | 40 |
| C₂² × C₃ | 564 | 53 | 1 | 12 |

All 3,178 eligible masks have three or four atoms. All cross-image exclusions passed. No eligible tetrad contradicted the classification. For the six- and seven-site upper witnesses, the submitted real charts fix three row sums and use the pairwise real products and total squared length of the non-DC coefficients. At six sites one omitted product is forced on both masks by the singleton occupying the partial row's missing column. The supplied rational Jacobians pass. [row_rank.py](crosscheck/row_rank.py) independently gives full physical-complex ranks 11 and 12 on **both** masks of the corresponding pair at a common Gaussian-integer seed, in their common directed-lag spaces. The three occupied quotient rows have trivial translation stabilizer and inversion fixes every quotient label. At eight use the reviewed cyclic construction. For k≥9 the partial row has three distinct cyclic gaps, so its reversal cannot be a translate. Different occupancies prevent inversion from swapping the two rows, and their quotient displacement has order greater than two. Embedding in a higher-rank product preserves all intrinsic inequivalences since any admissible translation must be a difference of two occupied subgroup sites. This establishes failures on some ambient group of each stated rank, for each specified k.

### Random-support proof

The cyclic predecessor proves the sufficient condition k≥3e+4, including a possible antipodal edge. Applying it directly with the grid volume substituted for the period would be unjustified. The present proof adapts the argument with the stronger source restriction of no involution edge, and obtains k≥3e+3. A rival's e_T repeated-edge excess costs at most 2e_T edges in multiple bins. At most e additional singleton edges match multiply occupied source bins. The number of extra target bins is e−e_T, also bounding the number of singletons in those bins, even ones invisible by cancellation. The total discarded is at most 3e≤k−3. A vertex outside all triangles would require at least k−2 discarded edges. The norm identity forces the triangle-recovered magnitude monomials to permute the source magnitudes generically. Distinct doubles supply the two-anchor uniqueness needed to grow an aligned triangle, and the connected oriented products propagate relative phases.

For M=Nᵈ there are 3 times the sum of binom(k,3) and binom(k,4) unordered pairs of different edges. Reveal all but a nonshared endpoint **of these edges only**. There are at least M−3 choices left and at most two yield folded equality. A multiplicity-r bin costs r−1 excess and contributes binom(r,2) collisions. Markov's inequality with threshold 1+floor((k−3)/3) gives order k³/M for growing k. The involution-edge union bound adds at most binom(k,2)(2ᵈ−1)/(M−1). Both vanish in the claimed regime. For bounded k≥3 the collision estimate itself tends to zero. Singletons and non-involution pairs are directly recovered. The finite 40 × 80 × 40 example has failure bound 660/127997 + 315/127999, below 0.008.

### Census, software and formal statements

The independently computed C₃² count is three eligible affine classes. I enumerated all invertible two-column matrices over the three-element field on the eligible masks, separately from the stricter fixed-label equivalence for testing fibres. Five is the maximum folded-bin count in this group, so the through-four check exhausts every eligible size. For the other grids, [probes.py](crosscheck/probes.py) tallies the supplied **prescribed-site** columns. The four failures on C₅² split into three filters and one mean exchange. The nine on C₃³ split into five filters, three channel reflections and one mean exchange. The positive counts are 1,648 and 494, and 217 on C₇² through six sites. The supplied verifier checks the orbit-size sums and D row by row. The thirteen-class test constructs twins for a particular real input in each class.

I ran verify.py, all nine reference tests, and the standalone Lean check under their caps. I inspected all definitions and proofs in Check.lean. KleinTriangle.equal_data uses both integer components of the conjugated product at every lag. KleinTriangle.different_magnitude excludes the rival's squared magnitude at the origin from every source site. FiveSites.equal_data is the scalar real lag identity, and FiveSites.inequivalent_sites checks the mismatch of zero sets for each translation and reflected translation. Each theorem uses kernel decide and reports only propext, Classical.choice and Quot.sound. The formal statements certify concrete seeds. Genericity and thresholds use the separate mathematical arguments.

The API passed the trivial group [1] for empty and singleton masks, and the [2,2,2] independent tetrad in both fields. An empty factor list, repeated sites, and masks larger than the group (both an out-of-range and a duplicate construction) raised the intended ValueError. No unexpected crash occurred on those inputs.

### Corrections and coverage limits

* The five-site seed itself is affinely equivalent even as a weighted pattern. Quoting the counterexample requires the paper's fixed-label convention. The higher-dimensional odd-prime restriction also needs explicit attribution as an extrapolation. The journal-linked typeset Appendix E numbers the three general statements E.1–E.3. [Typeset Appendix E, p. 29](https://epubs.siam.org/doi/pdf/10.1137/20M132136X#page=29)
* “Generic failure” for a vacancy established by an implicit-function argument means that the assertion of generic uniqueness is false. The argument gives a real Euclidean open set of failures. A conclusion that almost every weight on that mask is ambiguous would require more.
* Swapping the two coordinates of the README's five-site mask and calling the API on [4,2] yields two “undecided” verdicts. On [2,4] it reports generic known-site recovery and support failure. This is a reproducible coverage defect for valid equivalent factor presentations. Both return D=6. No false affirmative verdict arose in the adversarial cases.
* The 339 CRT “comparisons” in verify.py recompute D on the CRT images and check affirmative statuses in the **old** cyclic table. They do not look up a matching row or invoke the current classifier on those 339 inputs. They check consistency with the current theorem, not a row-to-row implementation comparison.
* Steps 1–5 were completed at the requested scope. I did not regenerate the large censuses, independently solve every larger prime-grid fibre, benchmark the general algebraic fallback, or re-referee the cyclic predecessor. I read the primary Appendix E and the relevant prior reviews and proof sections. I did not read the entire journal article or every later proof.
* Step 6 was a bounded priority search on 2026-11-30 for the title, errata, finite abelian groups, higher-dimensional fixed-support counterexamples and the named authors. The finite-alphabet paper restricts the weights, the generic-basis paper varies the prior, Ghosh–Rigollet study sparse MRA, the Mickelin paper uses orthogonal-group autocorrelations and the Katz work uses third-degree invariants. I found no erratum changing the checked conjectures and no earlier proof of these precise thresholds or vacancy families in the sources screened. Historical priority remains unverified. [Finite alphabets](https://www.sciencedirect.com/science/article/abs/pii/S1063520323000325) · [Edidin–Suresh](https://www.sciencedirect.com/science/article/abs/pii/S1063520326000369) · [Ghosh–Rigollet](https://arxiv.org/abs/2106.12996) · [Bendory–Edidin–Mickelin](https://arxiv.org/abs/2402.03787) · [Bendory–Edidin–Katz–Kreymer](https://arxiv.org/abs/2508.02674)

### Reproduction

From the repository root, use the installed tools environment, the referee scratch directory, and one job at a time.

```bash
: # Set up the solver tools on PATH before running.
r=results/sparse-periodic-higher-dim
d="$PWD/.scratch/referee-sparse-higher-dim"
mkdir -p "$d"
job() {
  lean/capped.sh -m 6G env TMPDIR="$d" OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 "$@"
}
for script in witness small row_rank probes; do
  job python "$r/crosscheck/$script.py" || break
done
job python "$r/verify.py"
job python "$r/reference/test_recovery.py"
(cd lean && ./capped.sh -m 12G env TMPDIR="$d" LEAN_NUM_THREADS=2 lake env lean "../$r/Check.lean")
```

### Summary

Four sites is the sharp uniform support guarantee in both physical fields under the strict folded-lag hypothesis.
The five-site masks are inequivalent at fixed labels, although an affine relabelling matches even the displayed weights.
The prime-square pair defeats prescribed-site recovery. The punctured lines defeat support recovery.
The one-dimensional prime-period conjecture survives these examples.
All requested small-group fibre checks, the three-class census spot check, the nine tests and four Lean proofs passed.
The larger censuses received a bounded audit. The random exponent is sufficient, with sharpness unresolved.
The reference tool misses the coordinate-swapped five-site example.
