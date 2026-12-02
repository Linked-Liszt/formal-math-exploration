# Seven-direction Lean proof log

The three targets in Statement.lean are frozen. They use integer determinants, natural counts, and no normalization of the direction representatives.

## Geometric plan before implementation

Work over the rationals, which suffice for evaluation kernels of integer matrices. After dividing two independent cubics by their rational gcd, shear coordinates so the first coordinates of the finitely many sites are distinct and both residuals have full degree in the second coordinate. Only finitely many shears fail. Use a univariate resultant over ℚ[X]. Its nonvanishing requires passing coprimality to ℚ(X)[Y] by Gauss's lemma. Its zeros include the first coordinates of common sites by the resultant combination identity. The required degree bound is mn, where m,n are the actual total degrees. In each nonzero Sylvester determinant term the sum of the selected Y-indices is mn (subtract the row shifts from the sum of the column indices). The sum of the X-degree bounds is therefore nm+mn−mn. The cases of constant residuals are immediate. This gives the needed finite-set Bézout inequality without intersection multiplicities. The hull and rational finite-group arguments in NOTES.md are separate obligations after that inequality.

## Witness and cancellation

Witness.ten_attained_proved (namespace XrayMath.Ghost throughout) checks the union's occupied labels by kernel reduction. Every other fiber is empty. Projections.sum_projection_eq groups any additive weight by the line label, so power_sum_eq and cards_eq follow in all seven views. cancel_common uses the disjoint count decomposition inside each fiber. difference_lower_bound_of_disjoint_bound takes A explicitly and derives B, including nonemptiness on the specified side.

## Projective moments

Moments.moment_low and moment_seven work in any commutative rational algebra. Choose a rational shear avoiding the seven forbidden denominators, so all normal directions occur as distinct finite roots. The seventh-degree proof subtracts a multiple of the direction product cancelling its top coefficient. The residual has degree below seven and vanishes at all seven roots. Homogenizing and undoing the shear returns both identities in the original coordinates.

## Integration and evaluation kernels

Integration.coeff_moment extracts the binomial factor and the signed mixed moment for each exponent. matches_six covers every rational bivariate polynomial of bounded total degree. cubic_transfer applies it to a square. Cubics.cubic_dimension computes the dimension using the monomial basis indexed by the ten exponent pairs. cubic_kernel_nontrivial gives a nonzero cubic of degree at most three on nine sites. two_common_cubics proves the dimension of the common vanishing subspace is at least two under degree-seven matching. A rational linear functional separating all sites exposes its unique minimum. Surjectivity on that colour would interpolate its indicator, contradicting the square and weighted-square identities. This works whichever colour contains the minimum.

## Seventh moments and Bézout

Seventh.matches_seven_of_hankel needs only HankelFull D, the explicit five-row, four-column rational kernel condition, beyond nonparallelism, equal counts and the nine-site bound. Multiply a nonzero kernel cubic up to exact degree three. The four top coefficients form a nonzero vector. Testing against all five quartic monomials annihilates its Hankel image if the degree-seven multiplier is nonzero.

The resultant plan was superseded by the finite-dimensional argument written in PROOF.md. Bezout.finite_bezout proves the sharp mn bound for any finite collection of distinct common lattice zeros of relatively prime nonzero rational plane polynomials of degrees m,n ≤ 3, including degree zero. Its degree-nine indicator polynomials interpolate up to ten sites. Products in the intersection of the two spaces of multiples are divisible by fg by IsRelPrime.mul_dvd. No statement about the projective completions or algebraic closure is needed.

## Balancing and common component

Hankel.hankel_of_balanced clears all denominators by 105. Reduction of the product has the form X³Q with Q(0)=1. The first four Hankel rows determine the four coordinates in reverse order modulo two. Transporting the determinant through the integer cast gives rational injectivity. Coordinates.matching transports each histogram by an integer determinant identity. Balance.balanced_realization minimizes the ordered-pair energy among ghosts of a fixed colour size. Its minimum is 2-primitive and has each nonzero parity class of size at most three. This proves the needed reduction of the lower-bound problem to balanced representatives. It does not claim the rational matrix in an arbitrary unbalanced basis is the same matrix.

CommonFactor.common_conic constructs a nonzero rational polynomial of degree at most two containing all sites. It uses the small-exception interpolation argument in PROOF.md, avoiding the hull-count step. The final conic exclusion plan in PROOF.md uses only distinct chord partners and the bound of eighteen sites.

## Conic exclusion and assembly

The conic route in PROOF.md is now fully formalized. Chords.ChordChart.not_two_levels rules out a pair of parallel coordinate levels by comparing the translations induced by two transverse directions. ChordChart.not_parabola compares reflections of a finite coordinate set by summing its elements. Hyperbola.quadratic_roots_bound bounds the size of a group of n-th roots in a field of degree at most two over ℚ for 1 ≤ n ≤ 18. The proof uses a primitive generator, cyclotomic irreducibility over ℚ and the exact totients for orders through eighteen. ChordChart.not_hyperbola obtains the seven distinct multipliers from chord partners, erases zero from the coordinate sets before multiplying, and includes the reducible case XY=0.

Conic.ChordChart.conic_coefficients_zero completes the square, adjoining a root of X²−Δ only in the nonzero-discriminant case. LatticeConic.conic_exclusion obtains a distinct partner from the opposite colour in every occupied fiber and covers all rational plane polynomials of total degree at most two. The argument uses at most eighteen sites in the conic classification. Proved.disjoint_lower_bound_proved applies it precisely under the contradiction hypothesis of at most nine points per colour. Proved.difference_lower_bound_proved then cancels the intersection. No geometric or rank hypothesis remains in either theorem.

## Verification

From lean/, `./capped.sh -m 12G lake build` succeeded (18481 jobs including cached dependencies). A separate scratch Lean invocation under the 6G cap compared the declaration types of A, B and C to their frozen counterparts using definitional equality. All three comparisons succeeded. Each proof module's printed main declarations reported the same three axioms. The final main outputs were

```text
'XrayMath.Ghost.disjoint_lower_bound_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'XrayMath.Ghost.difference_lower_bound_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'XrayMath.Ghost.ten_attained_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Only the three target placeholders in Statement.lean contain sorry. The formalization uses kernel computation for the example. The entire lower bound is universal over integer coordinates and direction representatives. All target obligations are closed. The independent statement of Hankel rank in every unbalanced basis and the general rational affine group classification were bypassed. Neither serves as an assumption. No error requiring a repair of the written lower bound was found.
