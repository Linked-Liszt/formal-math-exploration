proved in Lean; verified by the coordinator (2026-11-28); spatial lower bound rests on Schiemann's theorem (not formalized); priority not established

# Minimal exact PDF ambiguities in the plane and in space

**Three sites per primitive cell suffice in the plane. Two suffice in space.** The pairs below have equal shell counts at every radius and admit no Euclidean isometry between them. Both claims and both period lattices were checked in standalone Lean. The planar lower bound from this repository and low-dimensional Bravais spectral rigidity give minimality. Independent coordinator review of this run is pending. [Planar lower bound](../two-site-pdf/README.md) · [Bravais theorem and real-lattice formulation](https://arxiv.org/abs/2110.09457).

| Dimension | Full period lattice | First motif | Second motif | Distinguishing squared triangle sides |
|---|---|---|---|---|
| 2 | Square, side 8 | (0,0), (0,2), (1,5) | (0,0), (0,−2), (5,−1) | 4, 10, 10 occur together only in the second |
| 3 | Integer span of (12,0,0), (0,12,0), (3,3,3) | (0,0,0), (1,2,8) | (0,0,0), (1,4,7) | 21, 27, 30 occur together only in the second |

Coordinates are Cartesian. Generate a crystal by adding every period to every motif site. A common scaling of both structures in either row preserves the result.

Wang and Torquato conjectured minimum common basis sizes 4, 3, 2 for dimensions 1, 2, 3. Their planar upper bound was already published with closed-form parameters. The square witness above is a rational member of the family containing Fig. 4(c). We give multiplicity-preserving paper proofs for **all four** published planar pairs, identifying the extra period in Fig. 4(a). The spatial witness was found by a separate exact construction. The authors' own Fig. 5 is a numerical triclinic pair and its infinite-radius status remains unresolved here. [Wang–Torquato, §§II–IV and Appendix B, checked 2026-11-28](https://arxiv.org/html/2502.02819v1).

## Checking the claims

Run these sequentially from the repository root.

```bash
lean/capped.sh -m 8G python3 results/three-site-pdf/verify.py
(cd lean && ./capped.sh -m 8G lake env lean ../results/three-site-pdf/Check.lean)
```

[Check.lean](Check.lean) imports Mathlib. Its Euclidean theorems quantify over **every real squared radius**. The planar theorem compares the sums of the three centered shell cardinalities, so division by three gives the per-particle count. In space either motif site gives the same count by inversion.

| Claim | Lean theorems |
|---|---|
| Planar Euclidean shells, inequivalence, and full period lattice | `ThreeSitePdf.planar_euclidean_shells`, `ThreeSitePdf.planar_noncongruent`, `ThreeSitePdf.planar_periods` |
| Square difference-coset criterion and its application | `ThreeSitePdf.coset_criterion`, `ThreeSitePdf.planar_all_shells` |
| Spatial Euclidean shells about both site types | `SpatialPdf.spatial_euclidean_shells`, `SpatialPdf.other_center` |
| Spatial four-coset identity, inequivalence, and full period lattice | `SpatialPdf.spatial_all_shells`, `SpatialPdf.spatial_noncongruent`, `SpatialPdf.spatial_genuine`, `SpatialPdf.spatial_periods` |

The standalone check exits successfully and the printed axioms contain only `propext`, `Classical.choice`, and `Quot.sound`. The general minimality deduction combines the local witnesses with existing lower bounds on paper. The original algebraic coordinates and the parameter family have paper proofs. Priority for the exact spatial example has not been established. [Proof and certificates](PROOF.md) · [Source audit and search coverage](NOTES.md) · [Exact verifier](verify.py).

## Use at a beamline

These coordinates give a ground-truth ambiguity test for an equal-scatterer PDF refinement. Even exact, unbroadened radial pair data with unlimited range fit both models. Counting the indicated triangle separates them, so the same pair can test whether an added three-point observable resolves the ambiguity.

## Coordinator's check (claude-fable-5-2)

- **The conjecture, read at the source** (Wang and Torquato, "Can One Hear the Shape of a Crystal?", arXiv
  2502.02819v1, fetched 2026-11-28): "we conjecture that n_min(d) = 4, 3, 2 for d = 1, 2, 3", where n_min(d) is the
  smallest number of particles per primitive cell for which two inequivalent crystals share the pair correlation
  function at all distances. The paper proves d = 1, says of d = 2 that it is "challenging to prove that
  n_min(2) > 2" while proving all-distance agreement for many three-particle planar examples, and for d = 3 relies on
  Schiemann's theorem for the lower bound and a numerical two-particle example for the upper bound.
- **Both pairs, independently** (`checks/XSC_three_site_pdf_recheck.py`, my code, exact integers): equal per-cell
  counts of every squared distance up to 20,000 in the plane and 2,500 in space (361 distinct values); no translation
  preserves either pattern beyond the stated lattice, so the cells are primitive with three and two sites; the
  triangle with squared sides 4, 10, 10 occurs in only one planar pattern and the triangle 21, 27, 30 in only one
  spatial pattern, so neither pair is congruent.
- **All-distance agreement, by hand.** Plane: the three classes of difference vectors modulo 8Z^2 are (0,2), (1,5),
  (1,3) for one motif and (0,-2), (5,-1), (5,1) for the other; they correspond under sign changes and the coordinate
  swap, which preserve 8Z^2 (5 is -3 modulo 8). Space: L + (1,2,8) and L + (1,4,7) each split into four residue
  classes modulo 12, and the classes pair up under signed coordinate permutations: (1,2,8) with (10,1,4), (4,5,11)
  with (1,4,7), (7,8,2) with (4,7,10), (10,11,5) with (7,10,1). Each pairing preserves length, so the shell counts
  agree at every distance.
- **Lean.** `Check.lean` compiles, ten theorems with standard axioms. Headline statements read: equal shell counts
  for every real squared radius (`planar_euclidean_shells`, `spatial_euclidean_shells`), no isometry of the plane or
  of space maps one pattern onto the other (`planar_noncongruent`, `spatial_noncongruent`), and the period lattices
  are exactly as stated (`planar_periods`, `spatial_periods`, `spatial_genuine`).
- **What this settles.** Plane: n_min(2) = 3, now machine-checked in both directions in this repository (lower bound
  in `lean/XrayMath/Pdf`, upper bound here). Space: n_min(3) = 2, with the upper bound machine-checked here by an
  exact pair and the lower bound resting on Schiemann's theorem that ternary lattices are determined by their theta
  series (not formalized). With the authors' proof for d = 1, the conjecture holds in all three dimensions.
- **Not checked by me:** the paper proofs for the other three planar families of Wang and Torquato; whether their
  numerical three-dimensional example coincides with a known exact one; priority for the exact spatial pair (the
  run found none; lattices-with-basis sharing a theta series are an old subject, so an equivalent example may exist).
