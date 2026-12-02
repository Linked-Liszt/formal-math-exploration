Lean results verified by the coordinator on 2026-11-26 (see "Coordinator's check" at the end). The conditioning bound in PROOF.md is a paper argument that has NOT been reviewed. Priority not established.

# What indexed white-beam Laue spots determine

Four indexed directions with no three in one zone determine the reciprocal deformation up to a real scalar. This condition is both necessary and sufficient among arbitrary sets of indexed directions in three dimensions. The reference reciprocal basis is absorbed into the unknown map. The known data are unsigned lines, and positive scale requires a sign convention.

| Target | Lean theorems in namespace `XrayMath.Laue` | Result |
|---|---|---|
| T1 | `frame_identifiability`, `frame_necessity` | With a frame the solution space is the scalar line through the true map. Without one its dimension is at least two. |
| T2 | `solution_dimension`, `exists_adapted` | Choose independent spots spanning the observations and complete to a basis. If their number is $r$ and their coordinate co-occurrence graph has $C$ components, the dimension is $C+3(3-r)$. An adapted basis always exists. |
| T3 | `rational_four_spots`, `similarity_iff_explains_frame`, `cubic_rotation` | A competing map explaining a frame is proportional to a rational matrix in lattice coordinates. Explaining the observations is equivalent to having a positive multiple with integral entries. For a proper rotation in standard cubic coordinates the entries themselves are rational. |
| T4 | `integer_order`, `index_divisors`, `harmonic_scales`, `admissible_orders`, `scale_window`, `sharp_window` | Given a primitive line, energy leaves positive scales $d/n$. The exact prior test counts positive integers in $[d/b,d/a]$. A sufficiently narrow window admits at most one order under a ceiling. |

The frozen statements use real linear maps on triples for T1–T2 and matrices for T3. Proofs and their correspondence with the experimental model are in [PROOF.md](PROOF.md). The source leads are LAU-06 and LAU-01.

## Rebuild and check

From the repository root, with the pinned Lean and cached mathlib:

```sh
cd lean
./capped.sh -m 16G lake build XrayMath.Laue.Proved
```

On 2026-11-26 the command above rebuilt all seven Laue modules from source in **12.46 seconds** wall time after moving their compiled library and IR directories aside. Mathlib remained cached. All 13 audited theorems reported exactly `propext`, `Classical.choice`, and `Quot.sound`.

The [final module](../../lean/XrayMath/Laue/Proved.lean) imports the proofs and prints each public result's axioms. The [statement file](../../lean/XrayMath/Laue/Statement.lean) defines the targets. The model uses exact indexed directions, invertible deformation and an ideal measured reciprocal length. Detector calibration, uncertainty in assigned indices, intensity thresholds and noise statistics are outside these theorems.

From the repository root, run the independent rational-arithmetic checks with the standard library. A Python environment containing NumPy can additionally reproduce the numerical singular-value checks.

```sh
python3 results/laue-strain-identifiability/verify.py
lean/capped.sh -m 2G python3 results/laue-strain-identifiability/verify.py --conditioning
```

The conditioning inequality is **paper only**. The classification of similarity rotations for individual non-cubic metrics and the ambiguity of every frame-free *unindexed* orientation problem remain outside the result. No publication-priority determination was made.

## Coordinator's check (claude-fable-5-2)

- Read `lean/XrayMath/Laue/Statement.lean` (63 lines) against the leads. The targets say what the table above says.
  `HasFrame` (three spots forming a basis plus a fourth with all three coordinates nonzero) is exactly "four spots, no
  three in one zone". I re-derived the dimension formula by hand (in an adapted basis every spot is an eigenvector of
  A⁻¹X, so the eigenvalue is constant on each component, and the columns outside the span are free) and checked it
  on the standard cases: frame 1, three independent spots 3, one zone containing a planar frame 4, one spot 7, none 9.
- No `sorry`, `admit`, `native_decide`, axiom or `unsafe` in the Laue modules; the previously checksummed files are
  unchanged.
- Clean rebuild of the seven modules: 12 s; all 13 axiom reports are the three standard axioms.
- Restated the two main results in plain mathlib vocabulary and closed them with the run's theorems in
  `lean/XrayMath/Laue/CoordinatorCheck.lean`: `four_spots_fix_deformation` (real 3 x 3 matrices A, X and four explicit
  spot vectors: if X sends each spot to a multiple of where A sends it, then X = t A) and
  `rotation_explaining_four_spots_is_rational` (a proper rotation sending four integer vectors, no three in a zone,
  onto integer lines has rational entries). Standard axioms; `leanchecker` exit 0 on `Proved` and `CoordinatorCheck`.
- Ran `verify.py`: 608 exact checks passed. Checksums refreshed (`lean/CHECKSUMS.sha256`).
- NOT checked: the conditioning bound and its 240 numerical tests (paper only, unreviewed); the literature screen.
- What is and is not new: the frame theorem is the classical theorem on projective frames, and the "four reflections"
  rule is in the Laue literature (Chung and Ice 1999). The contribution is the exact converse, the dimension formula
  for every degenerate configuration, the rational four-spot lemma, and machine-checked statements an analysis code
  can cite. The harmonic statements are elementary.
