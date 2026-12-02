> Five-source determination follows from the published baseline quartet. Dilation changes the quartet. The proposed extension allowing only baseline avoidance fails when the fifth source lies inside the polygon. [Independent cross-check](CROSSCHECK.md)

paper proof (unverified)

# Unbounded discrete point X-rays

**A determining noncollinear lattice design exists.** Take (0,0), (1,0), (2,0), (5,0), (0,1). Under joining-line avoidance this follows immediately from the published determining baseline quartet. **Whether a noncollinear quartet determines at its prescribed integer positions remains unresolved.** Every noncollinear quartet, including one with a collinear triple, fails after a computable common integer dilation. The distinction matters even on a line: the first spacings at which certain lattice polygon witnesses exist are 21 and 15. [Dulio, Gardner and Peri, §2.4, Corollary 2](https://doi.org/10.1007/978-0-8176-4543-4_2) · [Proofs](PROOF.md)

We count sites on every whole line through a source. Each finite specimen equals all integer points of its convex hull. The general avoidance condition forbids sites on joining lines. A **vertex switch** below has a common convex polygon, all changed sites at its vertices, and its hull disjoint from the joining lines. The constructions give equal counts even on oriented rays. The polygon exclusions specifically concern this construction; a general collision can have different geometry.

## Source count and size of a switch

- There are infinitely many **projectively inequivalent twelve-source designs** with no three collinear and 24 changed sites. On the earlier rational curve, for *every* positive odd l use the cosets through lA, 3lA, −4lA. The real oval proves convexity and joining-line avoidance uniformly. The explicit A has infinite order: 12A reduces to (7,21) modulo 23, whereas the known rational torsion has exponent 12. [Generator](family.py) · [PARI commands](family.gp)
- **Twelve is sharp** for rational exterior vertex switches with exactly two vertices per source. Eleven sources require at least 24 vertices in this model, attained by restricting the twelve-source example. For thirteen sources the lower bound is **40 vertices anywhere in the plane**. The proof combines a geometric obstruction with seven small DRAT refutations on cyclic indices. No thirteen-source collision was found.
- More generally, on a polygon with 2n vertices the source count satisfies **m=o(n)**. Exterior pencils act as reflections on the cyclic vertex order. Four reflection indices in arithmetic progression force two suborbits onto one cubic; the order of the step is at most twelve and cannot be eleven. A positive density of indices contradicts the four-term progression theorem. Thus an unbounded family of source counts would need superlinearly many vertices or a different switching mechanism. Sparse index sets can pass this test. [Four-pencil proof](PROOF.md#the-four-pencil-progression-theorem) · [Szemerédi](https://doi.org/10.1007/BF01894569)

## Four prescribed sources

For a frame (no three collinear), the proof parametrizes **every strictly convex eight-vertex switch** with whole-hull avoidance. After choosing the source order, three rational numbers determine the other coordinates by rational formulas. Integrality is tested after returning to the supplied affine chart. An example gives an ambiguous axis-aligned square of side 84. Transporting this octagon, with a finite check of chamber and divisibility conditions, gives a certified ambiguous dilation for every rational frame. A separate shrinking argument works for three collinear sources and a fourth off their line. The result gives neither a general fixed-scale exclusion nor a reason to round the rational vertices. [Octagon formulas](reference/octagon.py) · [Square witness](witness-square84.json)

## Four or more on one line

| Source set | Result for arbitrary specimens under site avoidance | Result for lattice vertex switches with whole-hull avoidance |
|---|---|---|
| Seven on one line, or any collinear quartet with no ordering of cross-ratio 2,3,4 | Determines, by the published theorem | Excluded |
| All six collinear | **Complete decision.** Collision exactly when every quartet has an ordering of cross-ratio 2,3,4 | Same decision, constructive at the prescribed positions |
| All four or five collinear, all quartets pass, and the positions extend to a finite projective image of the six directions H in the proof | Explicit collision at the prescribed positions | Constructed by a Chinese-remainder lift |
| Remaining compatible collinear shapes: equally spaced quartet; five at t+g{−3,−1,0,1,3} | Every successful width test gives a collision. A failed width test leaves the general case unresolved | **Complete decision at each scale.** First successes are quartet spacing 21 and quintet scale g=15 |
| Four or more collinear plus an off-line source | Determines if it contains a published determining subsystem. General case unresolved otherwise | **Excluded at every size**, including the exceptional cross-ratios |

The mixed-case obstruction uses the classification of rational angles in plane lattices. Four parallel pencils force centrally symmetric vertex suborbits. An additional finite pencil would pair their main diagonals in reversed order. Their determinants would have to be constant, whereas their cyclic order forces both signs. The published extraction of a rational polygon from a general collision uses a baseline-dependent weighted centroid. It does not retain an off-line pencil. [Rational-angle classification, §7](https://arxiv.org/pdf/2005.13598) · [Four-source mixed-case proof](PROOF.md#four-on-a-line-and-one-off-it-all-exterior-vertex-switches-excluded)

## Smallest spatial cases

Every noncollinear lattice triple in three dimensions admits two full-dimensional convex lattice specimens with equal oriented point X-rays. A common apex lifts the planar construction. For four affinely independent sources, **at least ten sites must change** in any collision under site avoidance. Eight would force a projective sign-vector configuration; in every affine chart one color contains an opposite site in its hull, or a source lies in a specimen hull. Larger noncoplanar collisions remain unresolved. [Spatial proof](PROOF.md#smallest-spatial-cases-point-sources) · [Exact controls](spatial.py)

## Reference checker and evidence

Use the checker to certify a source design, generate indistinguishable phantoms, or ask about a specified detector field of view. A compact witness describes both complete specimens: fill the common hull of the red and blue coordinates with lattice sites, then delete blue for one specimen and red for the other. The standalone verifier checks supporting edges, ray matchings and joining lines. FLINT separately clips full lattice-ray counts and checks the dual polynomial pencil criterion. [Reference checker](reference/criteria.py) · [Independent verifier](verify.py)

From the repository root, the following commands replay the work. The wrapper sets the prescribed caps and uses a fresh scratch directory under the run slug.

```bash
bash results/point-xrays-general/replay.sh
: # Set up the solver tools on PATH before running.
D="$PWD/.scratch/point-xrays-general"
R=results/point-xrays-general
lean/capped.sh -m 6G env TMPDIR="$D" PYTHONDONTWRITEBYTECODE=1 python "$R/reference/criteria.py" '[[0,0],[0,1],[1,0],[1,1]]'
```

The CLI reports the status at the **input positions**. A witness on a dilation has separate fields for the scale and the dilated sources. If the unbounded test is inconclusive, the default CLI also decides the inclusive box [−2,2]². Supply `--box xmin xmax ymin ymax --output fresh_directory` to select a box. `--expand --output fresh_directory` searches growing centered boxes and leaves a proof per excluded box. This is a positive semidecision and may run indefinitely. The theorem-only Python API is `decide(sources)`. The fixed-box encoder and the previously refereed triple constructor are reused from the neighboring result. [Tests](reference/test_criteria.py) · [Archived solver](../seven-point-xrays/reference/solver.py)

- [Check.lean](Check.lean) certifies the earlier six-vertex data, the sliding induction conditional on the two geometric extension rules, one octagon polynomial identity, and the antipodal determinant identity. The geometric theorems, torsion classification and rational-angle classification are paper arguments. [Axiom report](lean.log)
- [classes.py](classes.py), [modes.py](modes.py) and [widths.py](widths.py) reproduce the finite cross-ratio enumeration, the 41 cyclotomic rank tests and an independent direct enumeration of bottom widths at the two first feasible scales. [Spacing-21 quartet](witness-spacing21.json) · [Scale-15 quintet](witness-baseline15.json)
- [offsets.py](offsets.py) generates the order-13 through order-19 index exclusions. At order 20 the index system is satisfiable; geometric existence there is unknown. A separate fixed-source DRAT certificate excludes a collision in [2,5]×[3,6] at the unit square. Proofs and hashes · [Replay script](replay.sh)

## Reading and priority

The 2007 chapter §2.6 asks about a determining noncollinear triple and determination by every noncollinear set of at least seven sources. The earlier result already supplies counterexamples to both. This run treats the stronger quantifiers above. I read the prior proof, notes and referee findings, the chapter's indexed collinear theorem and proof passages, and the complete local argument of Korchmáros–Nagy–Pace Proposition 6.1. I used the primary rational-angle paper's §7 classification and exceptional-angle lists, Taylor's cyclic coset argument and Szemerédi's four-term theorem. I did not audit the full proofs of Mazur's or Szemerédi's theorems, or all of the rational-angle classification. The chapter PDF mirrors failed and I could not read the full 2006 SIAM article. Its abstract, reference list and citing list were accessible. No author code or coordinate tables for the inaccessible parts were found. [Chapter](https://doi.org/10.1007/978-0-8176-4543-4_2) · [SIAM paper](https://doi.org/10.1137/040621375) · [Earlier referee report](../seven-point-xrays/CROSSCHECK.md)

Taylor already gives the complex multiple-perspective coset construction, and Korchmáros–Nagy–Pace already propagate a cubic for a full cyclic net. Here the propagation holds for just four fixed pencils, possibly a small fraction of the net. The searches in [NOTES.md](NOTES.md) did not establish publication priority for this specialization, the lattice lifting criterion, or the mixed-case obstruction. The proof and software await independent review. [Taylor, §I](https://doi.org/10.1017/S0013091500035720) · [Korchmáros–Nagy–Pace, Prop. 6.1](https://arxiv.org/html/1104.4439)

## For the cross-check

1. Check the two overlapping nine-point grids and their index signs. Verify exact torsion order in both smooth and singular cases, and the distinct reflection indices for exterior sources.
2. Check the four angular classes in the primary classification, the first-harmonic normalization, the 41 minors and the signs of the two antipodal determinants. The mixed exclusion is for whole-hull-avoiding vertex switches.
3. Reconstruct the width test from a rotated upper vertex; check the midpoint translation at half-integral quartet scales, CRT compatibility, and necessity of extracting concentric hexagons.
4. Test frame transport when the target horizon crosses the first proposed chamber. Check that the CLI distinguishes a dilated witness from a collision at the requested coordinates.
5. Rebuild the index CNFs from the progression theorem and compare the archived proofs and hashes. Confirm that the order-20 bit set solves only the index problem.
6. Check the odd-multiple cosets, the good-prime reduction at 23 and the projective-inequivalence argument. Seek overlap with the unavailable SIAM proofs before asserting novelty.

## Tool fixes after the cross-check

Formatting a large valid cross-ratio could exceed Python’s integer-to-string limit. A global obstruction could also bypass validation of a supplied box.
The API formats numerator and denominator exactly through Decimal and validates inclusive integer bounds before trying any obstruction.
Regression coverage is in [test_cross_check.py](reference/test_cross_check.py).

The box accepts a sequence of four ordered bounds or a pair of lower-left and upper-right lattice points. Sources and bounds use the same exact integer conversion as the specimen API. The regression runs the archived positive four-source box on an integer array, a memory view and nested points.

[Seeded spelling and oracle checks](reference/fuzz_spelling.py).

Box parsing and source geometry use exact integer coordinates, including integral FLINT rationals. The bounded solver accepts these values in flat or paired bounds. [Regression tests](reference/test_round3.py).
