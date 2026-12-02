# Lean proof log

The fixed targets in Pdf/Statement use a real basis, its integer span, cardinalities of squared-distance shells, and an isometric equivalence on the entire Euclidean plane. Both the genuine and mixed targets are placeholders. The initial elaboration required a noncomputable section for the integer span; this changes no type.

## Coefficient uniqueness

Use the difference of the two exponentially weighted functions. Choose the least disagreement by minimizing over the finite initial segment through a witness. Scaling by exp(s r) leaves coefficient r constant. For s ≥ 1 the absolute value is bounded by exp(r) times the absolute difference series at parameter 1. Apply Tannery's theorem to the real parameter and use uniqueness of limits.

Pdf/Coefficients.expSeries_injective builds, using Set.exists_min_image and tendsto_tsum_of_dominated_convergence. The auxiliary zero-series lemma requires absolute summability only at 1. The comparison theorem takes summability for all positive parameters so that subtraction commutes with the sum.

## Shifted Gaussian inversion

The pinned Gaussian/PoissonSummation file already proves Complex.tsum_exp_neg_quadratic with a complex linear term, stronger for this purpose than Real.tsum_exp_neg_mul_int_sq. JacobiTheta/TwoVariable and HurwitzZetaEven give the untwisted shifted series and summability. In ThetaLattice, complete the square with b = −ax + iy to get theta_shift_twist. Transform one row, commute the mixed double sum, then transform the other row with a twist equal to the first frequency times the shear. In the mixed sum the norm factors into independent one-dimensional Gaussians. For the input and output sums use the quadratic lower bound in summable_gaussian_plane. The result theta_plane builds for arbitrary shear, two positive scales and two real shifts, with both sides unconditional sums over integer pairs.

BasisTheta.shifted_theta_lattice states the requested complex identity on the actual integer span of an arbitrary real Euclidean basis. Its `cellArea` is base length times perpendicular height. The basis `reciprocal b` represents the two coordinate functionals via Fréchet–Riesz. The frequency units are cycles per unit length, so `phase x` means exp(2πix). The theorem has only τ > 0 as a hypothesis beyond the data. It includes the scale τ in both diagonal Gaussian parameters. BasisTheta.summable_shifted_gaussian proves unconditional summability; reciprocal_area proves unit product of direct and reciprocal areas by polarizing the inverse binary norm form.

The tempting product of two shifted one-dimensional cosine kernels separates a rectangle. In a sheared basis the row transform has a complex modulation depending on the outer summation index. Discarding the imaginary part before the second transform loses that modulation. The proof keeps it until ShellTransform.shifted_real. The triangular coordinate argument uses Complex.tsum_exp_neg_quadratic, HurwitzZeta.hasSum_int_evenKernel and Summable.tsum_comm, followed by reindexing with the restricted integer basis and finTwoArrowEquiv.

## Finite shells and assembly

Shells.shell_finite bounds the sites by a closed ball centered at −v. ZSpan.setFinite_inter gives finiteness, which justifies Nat.card in Statement. The reciprocal weight is a Finset.sum over this same construction on the reciprocal basis. Shells.weight_support_finite bounds the support below any cutoff. The equivalence mem_lattice_iff_pairings tests membership in the direct lattice by integrality of all reciprocal pairings. Its proof uses Basis.mem_span_iff_repr_mem, InnerProductSpace.toDual_symm_apply and induction on the integer span.

ShellTransform.group_shells uses HasSum.tsum_fiberwise and a bijection from the squared-norm fiber of lattice subtypes to the finite shell of ambient vectors. Negative-index direct counts vanish. scaled_weight_of_counts compares the reciprocal coefficients divided by their respective cell areas using expSeries_injective at s = π/τ. Setting t = 0 gives the area ratio, because the unnormalized weight at zero is 2 for every offset. area_weight_of_counts gives equal areas and all weights for the genuine comparison. bravais_weights_of_counts uses the same computation with scale 1/2 and offset zero on the Bravais side. It gives area(b) = 2 area(c) and weight(b,v) = weight(c,0). The latter is twice the ordinary reciprocal shell cardinality of c.

Reciprocal.pattern_isometry_of_match proves the geometric return to direct space. A linear isometry carrying reciprocal lattices onto each other preserves the integer-pairing test. Integer phase differences then place Fv−w in the target direct lattice, and F takes the first union onto the second. Rigidity.twoSite_rigidity_of_reciprocalRigidity and Rigidity.twoSite_ne_bravais_of_reciprocalExclusion formally assemble the two direct targets under **only** their respective reciprocal classification hypotheses.

## Reciprocal rigidity

| Paper lemma | Lean statement or remaining obligation |
|---|---|
| 1 | BasisTheta.shifted_theta_lattice and ShellTransform.area_weight_of_counts |
| 2 | Coefficients.expSeries_injective, for real coefficients of either sign |
| 3 | FirstShell.exists_first_visible, primitive_direction, first_shell_generators; LowShells.double_shear_unique in reduced coordinates |
| 4 | PrimitiveRows.primitive_shear_large in normalized coordinates, assuming visibility of at least one of the two nearest row-one directions on each side. Small-area weighted comparison outstanding |
| 5 | Unit-shell pair-count classification and the change to the paired-unit basis outstanding |
| 6 | LowShells.pairedResidual_least gives the exact residual minimum for 1/4 ≤ C < 1, including the endpoint. The full weight comparison at the tie and C = 1 is outstanding |
| 7 | Mixed P–D contradiction outstanding |
| 8 | Reduction.exists_reduced_generators; PhaseRecovery.common_cell_of_three_isolated and GenericCell.common_cell_independentGram. Fixed-lattice classification with overlapping directions outstanding |
| 9 | ShellTransform.bravais_weights_of_counts and the support calculation in Lemma 6. Index-two identification outstanding |
| 10 | Reciprocal.pattern_isometry_of_match; the mixed contradiction still requires Lemmas 8 and 9 |

FirstShell starts from positive shell weights. Nonnegative summands make nonzero weight equivalent to existence of a visible vector. Minimize over a finite sublevel set. Divide a vector's integer coordinates by their gcd and use Int.gcd_eq_gcd_ab to extend the primitive part to a generating pair. The first positive visible squared norm forces that gcd to be 1 or 2. In the latter case the primitive generator is extinct. Reduction finds a Gauss-reduced generating pair by minimizing the sum of the two squared norms on the finite product of bounded lattice subsets. Swapping generators, negating the second one, and replacing it by its difference with the first give the three reduced-form inequalities.

LowShells describes antipodal pairs by choosing one orientation. Its residual support already excludes the known horizontal row in D, or the two known unit pairs in the paired-unit form. All integer rows are quantified. Two D shears agreeing on residual support with the same k coincide by uniqueness of the least element. PrimitiveRows avoids numerical square roots in the large P–P comparison. Equality of two row-one indices implies equality of the shears by splitting a squared real equality into two signs and using integrality. If both nearest witnesses fall on integer squares, the interval contains at most one positive integer square.

PhaseRecovery proves that three cosines determine two phase coordinates up to a simultaneous sign modulo integers. The third cosine tests the difference. If it chooses the positive sign, the two coordinate differences are integral together or nonintegral together; in the latter case the individual cosine tests force both sums integral. The negative sign works with sums and differences exchanged. This supplies an actual direct-space rigidity theorem whenever the basis vectors of the common reciprocal cell and their difference each have isolated antipodal shells. GenericCell proves that condition from integer independence of the three reciprocal Gram coefficients, by extracting the integer coefficients of an equality of quadratic forms. This special case allows arbitrary offsets.

### Exact open formal goals

All names here are in XrayMath.Pdf. The genuine geometric goal is the proposition `ReciprocalRigidity`, whose conclusion `MatchingCharacters b c v w` requires one orthogonal F to work for **all** reciprocal vectors. The mixed goal is `BravaisReciprocalExclusion`. Their types are recorded as Prop definitions, with the conditional theorems in Rigidity taking explicit proof arguments.

The current normal-form support lemmas use real shears and integer coordinates. To combine them with the Euclidean finite sums, extend a first visible generator via first_shell_generators, reduce the second generator along it, then reindex the finite shells by the resulting integer coordinate bijection. Carry the contour scale and reciprocal area through this step. In P–P at small area and in P–D, equality of support alone cannot carry the argument: a horizontal pair and a row-one pair can coincide at 1, and a row-two pair can land on the competing shell. One must prove the **weighted** identities for these overlapping finite shells, with the extinct directions present in the lattice. The normalized residual-minimum lemmas intentionally give no identity for the sum of weights at a tie. The first mixed unit-shell equation to implement is paper Lemma 5, including exclusion of every |j|=2 pair. After shape alignment the three-isolated-pair result also needs extension to shells containing known horizontal multiples, the odd-row cancellation on the centered cell, and the rhombic, square and hexagonal symmetries. These are finite geometric classifications; the Poisson and coefficient arguments are already available without hypotheses about rationality or visibility.

## Verification

From lean/, `./capped.sh lake build` succeeded (18401 jobs including cached dependencies). Every main theorem printed by the new proof modules reports exactly `[propext, Classical.choice, Quot.sound]`. The two placeholders in Statement are the only occurrences of sorry or admit in Pdf; the proofs import the definitions and do not invoke either placeholder. Neither universal target has an unconditional Lean proof here. No priority or external specialist review is claimed for the completed paper argument.

## Second formalization run

2026-11-26. Both frozen targets have unconditional proofs in `XrayMath.Pdf.Proved`. All names in the table are in the namespace `XrayMath.Pdf`.

| Paper lemma | Status | Lean results and coverage |
|---|---|---|
| 1. Gaussian inversion and density | DONE | `shifted_theta_lattice`, `area_weight_of_counts`, `bravais_weights_of_counts` give the reciprocal weights and the area ratio for each comparison. |
| 2. Coefficient uniqueness | DONE | `expSeries_injective` identifies the coefficients on locally finite joint support. |
| 3. First visible shell | DONE | `first_shell_generators`, `reduced_completion`, `first_shell_frames`, `ShellFrame.genuine`. The construction keeps the chosen first generator and the common physical scale. `strip_decomposition`, `offMass_least`, `offMass_at_min` and `StripView.shear_eq` handle the D–D comparison, including ties. |
| 4. Primitive–primitive comparison | DONE | `primitive_shear` combines `primitive_shear_large` with `primitive_shear_small`. `SmallPrimitive.weight` gives three independent indicators below the upper endpoint. The comparison uses only indices strictly below that endpoint, so the additional row-one pair at zero shear does not enter. |
| 5. Partial unit shell | DONE | `primitive_unit_cover` and `primitive_unit_mate` handle both row-two parities and the three-unit-direction tie. `paired_frame_of_mate` orients the complementary pair and constructs the new reciprocal basis. `paired_strict_bounds` gives both strict endpoint bounds when the unit weight is four. |
| 6. Paired low shells | DONE | `pairedOff_least`, `pairedOff_low`, `paired_at_three`. The exact residual weight at the minimum is eight when the two candidate indices coincide. The endpoint at one quarter retains the additional unit-shell mass. |
| 7. Primitive–double exclusion | DONE | `StripView.exclude_full`, `StripView.compare_paired`, `paired_double_impossible`. The shell at squared index $13/4$ separates the exceptional case $C=3/4$, $z=1/4$. `match_first_shapes` assembles all three comparisons into an actual orthogonal equivalence of the reciprocal lattices. |
| 8. Offset on a fixed lattice | DONE | `fixedOff_low` and `off_eq_of_cos` remove known horizontal contributions. `centered_even_shell` cancels the odd-row contribution at the shell used for the half-phase case. `match_unequal_sides`, `match_equal_sides` and `match_hexagonal` cover every reduced Gram form. `matching_of_latticeMatch` produces one isometry matching the character on every reciprocal vector, for arbitrary offsets including half-lattice offsets. |
| 9. Bravais reciprocal sublattice | DONE | `bravaisReciprocalExclusion_proved` uses the pure first-shell frame, divisibility of each pure weight by four, and the two residual minima. `double_index_two_exclusion` and `paired_index_two_exclusion` implement the integer embeddings. `pure_index_two` proves that their even-first-coordinate image has exactly the half-lattice character's weights. |
| 10. Completion | DONE | `reciprocalRigidity_proved`, `bravaisReciprocalExclusion_proved`, `twoSite_rigidity_proved` and `twoSite_ne_bravais_proved` close the two universal comparisons. `bravais_shell_rigidity` proves the closing Bravais–Bravais observation for ordinary direct shell cardinalities. |

**Proof choices.** In the normalized calculations, `R` is the first visible squared length and `K` is the paper's squared normalized reciprocal covolume $k^2$. `weight_coordinates` identifies the physical finite sum at $Rt$ with the oriented coordinate sum at $t>0$. In the paired basis the formalization orders the generators as $(r,p)$, so the extinct direction is horizontal.

For the hexagon, let $a,b,c$ be the cosines on the three zero-sum directions. The shells at squared lengths $A$ and $3A$ determine $a+b+c$ and $ab+bc+ca$. The identity $a^2+b^2+c^2-2abc=1$ gives $abc$. Factoring the real cubic matches the unordered cosines, including repeated roots. The implemented reflections and swaps realize every permutation, after which `ShellFrame.match_three` fixes the relative phase signs. This gives the same conclusion as the complex cubic in the paper.

For the mixed comparison the proof stays on the aligned reciprocal lattice. The even-first-coordinate sublattice gives the character $(\pi,0)$ on the full centered form $A(i+j/2)^2+Hj^2$. Equality with $(\pi,X)$ at $4H$ forces $\cos(2X)=1$, contradicting genuineness. This uses the centered-cell calculation from Lemma 8 directly. Both original reciprocal hypotheses suffice as stated. The paper proof required no repair.

**Verification.** From `lean/`, `./capped.sh lake build` succeeded, including all 22 new modules. Each new module also passed a separate capped `lake env leanchecker` invocation, run sequentially. A scratch Lean file checked definitional equality of each proved type with its frozen counterpart. The four declarations printed the following axiom dependencies.

```text
'XrayMath.Pdf.reciprocalRigidity_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'XrayMath.Pdf.bravaisReciprocalExclusion_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'XrayMath.Pdf.twoSite_rigidity_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'XrayMath.Pdf.twoSite_ne_bravais_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A scratch check with exact rational forms and quarter-turn phases independently enumerated the small-primitive and paired shells for seeded rational parameters and selected boundaries. This included $C=1/4,1/2,3/4,1$. The universal arguments above are Lean proofs. All original checksums pass. No Lean obligations remain for the frozen targets.
