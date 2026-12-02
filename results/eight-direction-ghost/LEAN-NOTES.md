# Eight-direction Lean proof log

The statement is frozen in Ghost8/Statement.lean. The integer coordinates and the eight direction representatives come from the output and product order of verify.py. M3 names a line in §10, outside the assignment. Its exact-degree convention is explicit in §7. M1, M2 and M4 are marked in their respective sections.

## Verified scope

All three target types have unconditional proofs. The lower bound quantifies over every family of eight nonparallel integer directions and every pair of finite lattice sets. Only the three frozen placeholders use `sorry`. In the descriptions below the namespace is `XrayMath.Ghost8`, except for the extensions of the seven-direction chord and conic lemmas, which add names ending in `_22` in `XrayMath.Ghost` and its `ChordChart` namespace.

## (a) The example

`Witness.twelve_attained_proved` (file and declaration) verifies disjointness, both cardinalities, and every occupied bin in each view by kernel reduction. Membership outside the image of the union implies both counts are zero. The witness proof follows the seven-direction finite-support argument. The standalone Python verifier also reproduced the listed coordinates.

## (b) Polynomial moments

`Moments.moment_low` gives the zero form for each degree at most seven in any commutative rational algebra. `moment_eight` gives a rational scalar times the eight-factor product. Eight distinct roots in a rational shear chart determine the low-degree form and the octic up to its leading coefficient. The chart and homogenization steps adapt Ghost/Moments. The public moment and pairing definitions, the projection sum identity, the binomial coefficient extraction and the passage to arbitrary polynomials are reused unchanged. `matches_seven` concludes equality of sums of every rational bivariate polynomial of total degree at most seven.

## (c) Balancing and the two minors

`Coordinates.matching` transports bins under an integer matrix with nonzero determinant, trimming a common factor of three from direction coordinates when possible. `Balance.balanced_realization` produces a realization of the same colour size with each vector primitive at three and at most four representatives per projective residue class. The ordered-pair determinant energy changes by 56 times the valuation of the transformation determinant minus 14 times the number of trimmed vectors. Minimization over realizations avoids a separate change-of-basis argument for Hankel matrices.

`Residues.residue_minors` checks every ordered profile with four counts at most four summing to eight. The last count is determined by the first three. List multiplication by a linear factor is proved correct using polynomial coefficient lists. Four candidate row selections suffice for the six-by-four matrix. Three candidate principal minors suffice for the five-by-five matrix. A kernel `decide` checks that each list contains a nonzero determinant. Scratch enumeration was used to choose the lists. The proof requires no trust in the enumeration. Using the matrix constructor explicitly avoids excessive definitional unfolding of bare functions in determinant goals.

`Hankel.balanced_ranks` partitions the reduced factors by projective class and accounts for each factor's nonzero scalar. It lifts both minors through the integral coefficients scaled by 280, proving the rational cubic kernel is trivial and the rational middle rank is at least four. The result is stated on balanced coordinates, exactly where the assembly uses it.

## (d) Evaluation ranks and the signed form

`Evaluation.evaluation_rank_le` bounds the evaluation rank by the first colour size under matching through degree 2j. The square identity identifies the two evaluation kernels. `evaluation_rank_lt` proves the strict bound for disjoint nonempty equal-size colours under matching through degree 2j+1, using the exposed-site argument from Ghost/Cubics at arbitrary j.

`Pairing.gram_rank_bound` bounds the rank of the Gram matrix on vectors orthogonal to a totally isotropic subspace E. The test map on the orthogonal complement has E in its kernel and its image contains every Gram column. Rank-nullity and the dimension of the orthogonal complement give the bound. `middle_rank_bound` specializes to signed site weights and the five degree-four monomials. It proves the actual middle moment matrix has rank at most twice the difference between the colour size and the cubic evaluation rank.

## (e) Vanishing of the octic

`Eighth.matches_eight_of_cubic` tests a common exact cubic against degree-five monomials. Its top coefficients and the full-column-rank statement force the multiplier to vanish. This extends the cubic-kernel argument of Ghost/Seventh. In `Proved.matches_small` (private), failure of injectivity of cubic evaluation supplies that relation after multiplication up to exact degree three. Injectivity gives rank ten by the existing cubic dimension theorem. For colour size at most eleven the middle moment rank is then at most two, whereas a nonzero multiple of the product has rank at least four. Both branches prove matching through degree eight.

## (f) The quartic endgame

`Evaluation.four_quartics` proves that at least four dimensions of common quartics vanish under degree-eight matching and colour size at most eleven. `Bezout.finite_bezout` proves the actual-degree product bound through degree four for a finite set of common lattice zeros of relatively prime nonzero polynomials. It reuses the lattice site indicators. Interpolation on at most seventeen sites uses polynomials of degree sixteen and the ambient space has dimension 153.

`Quartics.conic_of_four_quartics` works by descent on the degree of a common relation. For degree three or four, at most three dimensions of quartics can be divisible by that relation. Choose a common quartic escaping divisibility and divide both by their gcd. Bézout bounds the sites away from the gcd. A constant gcd contradicts the support size. A quadratic or cubic gcd absorbs its exceptions by `Exceptions.remove_exceptions`, then descent continues. For a linear gcd, choose another nonzero line through two exceptional sites (or all of them if fewer). The product of the two lines has at most seven exceptions and degree at most two. Degree-eight matching eliminates the exceptions. This argument uses the extra matched degree available in the final application. The standalone sixteen-vertex hull count and the paper's stronger degree-seven version of Lemma 6 were bypassed.

The original conic exclusion had an eighteen-site hypothesis in the root-of-unity calculation. `LatticeConic.conic_exclusion_22` generalizes it to twenty-two sites. `Hyperbola.quadratic_roots_bound_22` checks the totients through twenty-two, and `Conic` carries the bound through the same classification. The chart, affine substitutions, parabola exclusion and two-level argument remain the original library's. Seven of the eight directions suffice here.

## (g) Assembly and checks

`Proved.disjoint_lower_bound_proved` uses a balanced realization, restricts to seven directions for the established lower bound of ten, and hence has more than sixteen sites. The quartic conclusion and the conic exclusion contradict a first colour of size at most eleven. `difference_lower_bound_proved` cancels common points on each view using the original projection library. Equality of colour sizes makes the first difference nonempty whenever the sets differ.

On 2026-11-26, from lean/, `./capped.sh -m 12G lake build` completed successfully (18517 jobs including cached dependencies). A separate scratch Lean check under the 6G cap compared the types of all three proved declarations with their frozen targets by definitional equality. All three matched. Every printed rung theorem and final target proof reported exactly the following dependencies.

```text
[propext, Classical.choice, Quot.sound]
```

No rung is assumed by the three target proofs. The alternative quartic endgame and reuse of the verified seven-direction minimum are proof choices. No mathematical error in the reviewed eight-direction claim surfaced.
