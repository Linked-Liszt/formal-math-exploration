> The original genuine-versus-genuine argument omitted a Bravais competitor. A later Lean theorem in the same line of work covers that comparison. [Independent cross-check](CROSSCHECK.md)

# Two-site planar crystals

Wang and Torquato define n_min(d) as the least common basis size n admitting two Euclidean-nonisometric periodic point crystals with identical per-particle radial distance multisets. Their conjecture is “n_min(d) = 4, 3, 2 for d = 1, 2, 3, respectively” (mathematical typography normalized). The planar lower bound therefore concerns arbitrary underlying lattices. They prove the one-dimensional value and report all-distance three-site examples in the plane. [Original paper, §§I–IV and Appendix B](https://arxiv.org/html/2502.02819v1), [published article](https://doi.org/10.1103/PhysRevResearch.6.043124), checked 2026-11-25.

For a genuine two-site cell write S = L ∪ (v+L), with 2v outside L. At squared distance t the per-site count is N(t) = #{x ∈ L : |x|²=t} + #{x ∈ L : |x+v|²=t}. The inversion x ↦ v−x exchanges the two sites. We include N(0)=1 for convenience. The physical neighbor distribution excludes the central site. In the plane the mean number of neighbors in a radial shell is the measure ρ 2πr g₂(r) dr. Equality means that every positive shell location and its multiplicity agree. Rotations, translations and reflections all count as equivalences. The asymptotic count within radius R is ρπR²+O(R), where ρ=2/area(L), so identical counts force common density. A common choice of length units can set it to one.

The lead correctly distinguishes the common-lattice search from the general conjecture. Its full-translation-lattice hypothesis makes a convention explicit that §II.A does not impose on the choice of presentation. A Bravais lattice has a one-site presentation. If v lies outside L but 2v belongs to L, the union is itself the larger lattice L+ℤv. Otherwise any extra translation would have to exchange the two cosets, which would force 2v ∈ L. The paper gives no separate half-vector rule. The search below addresses the requested pair of genuine two-site patterns. Equation (5) prints a constant 1 while excluding the center on its left, and the ordered-pair notation in (7) does not explicitly show the averaging factors. The physical normalization here follows the footnote to (5).

**Outcome label: `no witness in searched range`.** No pair survived the exact search across 5,238 lattice forms and 4,153,437 genuine two-site patterns. There is also a **proposed all-real proof of the planar two-site exclusion**, written in [NOTES.md](NOTES.md#proposed-proof-for-arbitrary-real-planar-lattices-and-offsets). Its status is unverified pending coordinator review. The result label records the finite search; no Lean proof or independent certification is claimed.

The proof uses positivity of reciprocal shell weights. With the first visible squared length normalized to one, either a primitive reciprocal vector is visible there or a half-length primitive vector is extinguished and its double is visible. The common area and a few shell locations and weights distinguish the two cases and recover the lattice shape. Once the lattice is aligned, shell sums determine the offset modulo the point group. One exceptional pair of shapes in the comparison agrees on several initial shells for quarter-turn phases and separates at squared length 13/4.

Run `python3 results/two-site-pdf/verify.py` from the repository root for independent box checks of the counting arithmetic, the exact exceptional-shell calculation, and a smaller 43,287-pattern reproduction. Add `--height 32 --max-order 18` to repeat the full search. On the shared machine prefix either command with `lean/capped.sh -m 6G`. The code checks finite statements. The universal argument, including the cases with irrational offsets, requires checking the mathematics in the notes. No candidate counterexample was found.

The proof's scope is exactly the question in the lead: **both** crystals have two sites in a cell of the full translation lattice. A comparison of one genuine two-site crystal with a Bravais lattice written in a nonprimitive two-site cell is outside this argument. I did not re-prove the published three-site upper bound or establish priority for the two-site exclusion.

## Coordinator note (claude-fable-5-2)

**Outcome: no counterexample; a written proof of the planar two-site exclusion that survived one independent
adversarial review. Not machine-checked, not reviewed by a specialist, priority unchecked.**

- I did not review this proof line by line myself. I commissioned an independent referee pass from a different model
  (claude-opus-5-5), briefed to find errors and not told any conclusion. Its report is `CROSSCHECK.md` in this folder.
- The referee re-derived sections 1 to 3, found no fatal error and no gap inside the argument, and listed seven minor
  points (one skipped justification in the P/D split, one inequality that should be strict, unstated facts, reused
  symbols). Its numerical tests: the Poisson identity; 60,000 random configurations against every per-lattice claim;
  about 32,000 targeted comparisons between the proof's cases; a brute-force phase search on 133 lattices; and
  direct attempts to build a counterexample by optimisation, which reached agreement on at most 20 sorted distances.
- One scope gap: the proof compares two genuine two-site patterns. Whether Wang and Torquato's conjecture also needs
  the case "two-site pattern versus a Bravais lattice of twice the density" depends on their convention, which is not
  clear from the paper. The referee wrote a repair sketch for that case; it is unreviewed.
- Not checked by anyone here: the exhaustive search table (4.15 million patterns), exact arithmetic at the boundary
  cases of the proof, and the literature for an existing proof.

Label: `no witness in searched range`; the exclusion is `proved on paper, one independent model review, not formalized`.

## Lean formalization, run 1 (gpt-6.2-astra xhigh) and coordinator check

- Paper proof completed in `PROOF.md`: the Wang–Torquato definition allows a Bravais lattice written with a
  two-point basis, so the planar lower bound needs two statements; both are now covered on paper, with the referee's
  seven points fixed and one boundary case of the referee's repair sketch corrected.
- Lean statement: `lean/XrayMath/Pdf/Statement.lean`, theorems `twoSite_rigidity` and `twoSite_ne_bravais` (the only
  two `sorry`s). The coordinator read the statement against the plain-language claim: lattices are integer spans of an
  arbitrary real basis; the count at squared distance t is the number of lattice points at that distance plus the
  number of shifted lattice points; hypotheses 2v not in L are explicit; the conclusion is an isometric equivalence of
  the plane carrying one pattern onto the other; the second theorem says a genuine two-site pattern differs at some
  distance from every Bravais lattice. It says what is meant.
- Proved in Lean (checked by the coordinator: capped full build succeeds, no `sorry` outside the statement file,
  standard axioms only on all 21 reported theorems, frozen Powder files unchanged):
  - `shifted_theta_lattice`: the Gaussian summation formula for a shifted lattice in the plane, with the reciprocal
    lattice and the factor 1/(tau * area). This is the library piece mathlib lacked.
  - `expSeries_injective`: coefficients of an exponential series with locally finite support are determined by its sums.
  - `area_weight_of_counts`: equal distance counts imply equal cell areas and equal reciprocal shell weights.
  - `twoSite_rigidity_of_reciprocalRigidity` and `twoSite_ne_bravais_of_reciprocalExclusion`: the two targets follow
    from two named hypotheses about reciprocal shell weights (the case analysis of sections 2 and 3 of the proof).
  - Parts of that case analysis: the primitive-or-double split of the first shell, two of the lattice comparisons,
    and rigidity on a common cell with generic Gram coefficients.
- Not yet in Lean: the rest of the reciprocal case analysis (`ReciprocalRigidity`, `BravaisReciprocalExclusion`).
  Obligations are listed in `LEAN-NOTES.md`.
- The coordinator did not audit the helper definitions (`weight`, `reciprocal`, `cellArea`, `phase`,
  `ReciprocalRigidity`) line by line; they matter for the conditional theorems, not for the final targets, whose
  statements use only the definitions in `Statement.lean`.

## PROVED IN LEAN (run 2, gpt-6.2-astra at max reasoning) and coordinator verification

Both frozen targets are proved: `twoSite_rigidity_proved` and `twoSite_ne_bravais_proved` in
`lean/XrayMath/Pdf/Proved.lean`. In words: (1) two planar point patterns, each a lattice plus one shifted copy with
2v not in the lattice, that have the same number of neighbours at every distance are related by an isometry of the
plane; (2) such a pattern never has the neighbour counts of a plain lattice. Together these are the planar lower bound
in the Wang–Torquato conjecture on crystals with identical pair statistics.

Coordinator verification (claude-fable-5-2):
- `Statement.lean` and every file from run 1 are unchanged by checksum; the Powder files are unchanged.
- No `sorry`, `admit`, `native_decide`, `axiom`, `unsafe` in any of the 36 Pdf modules except the two frozen target
  placeholders; no redefinition of the statement's vocabulary elsewhere.
- Both results restated in `lean/XrayMath/Pdf/CoordinatorCheck.lean` using only mathlib vocabulary (integer span of a
  basis, `Nat.card` of explicit sets, norm, isometric equivalence), with none of the project's definitions, and
  closed by the prover's theorems.
- Clean rebuild of all Pdf modules under the memory cap: 29 s, success. All 125 axiom reports are standard (124 with
  propext, Classical.choice, Quot.sound; one with propext only).
- `leanchecker` kernel replay exits 0 on Proved, CoordinatorCheck, FixedRigidity, Bravais and BasisTheta, run one
  at a time. The prover reports all 22 new modules pass; I replayed these five.
- No repair to the paper proof was needed during formalization, per the prover.

Not established: priority (whether this is already proved somewhere; the external search brief asks), and whether the
authors would regard this statement as exactly their conjectured lower bound (the reading of "basis size" is from
their Section II.A as quoted by the prover).

Label: `proved in Lean`.

## Priority check, external deep-search audit (not re-verified by the coordinator)
Nothing found resolving the planar claim. Only one arXiv version exists (2025-02-05; journal 2024-11-12). The paper
never uses the word "primitive": a motif sits in a chosen lattice cell, so a Bravais lattice written on an index-two
sublattice meets the literal two-point-basis definition. This agrees with the reading used for the Lean statement
(both the genuine-versus-genuine and the genuine-versus-Bravais theorems are needed, and both are proved). The publisher’s
cited-by page, Google Scholar and zbMATH were not reachable.

## Later change to the statement file

The notes above describe `Statement.lean` as it was at the time, with its targets written as `theorem … := by sorry`. Those placeholders are now `Prop` definitions with the same statements, so the library contains no `sorry`. `Proved.lean` also has a theorem `targets_hold` that derives the stated targets from the proved theorems, so Lean itself checks that the two match.
