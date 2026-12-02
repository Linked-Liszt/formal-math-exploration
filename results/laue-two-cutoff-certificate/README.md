paper proof with exact tables and a Lean-checked core; spherical-list results re-checked by the coordinator (2026-11-28); detector and tolerance results NOT re-checked; priority not established

# A two-cutoff certificate for cubic Laue indexing

With 1,729 primitive-cubic predictions at M=100 and true reflections allowed up to M′=150, the sharp wrong-orientation maximum is **601**, or **363** after excluding twins. For the illustrative 7–30 keV detector with 133 F-centred predictions, the sharp exact-direction acceptance counts are **6 for Ni, 6 for Cu, 7 for Al and 8 for F-model Si**, before adding a spurious-spot allowance.

Score distinct predicted lines, counting harmonics on one line once. If at most b observed lines are spurious and all genuine observations lie in the stated true envelope, accept cubic equivalence at **B+b+1** hits. At **U+b+1** hits the candidate is correct or a cubic twin. Missing true spots leave both cutoffs valid. To guarantee passage without help from spurious spots, the correct orientation must detect B+b+1 genuine predicted lines. Use the full predicted list or the actual visible count as denominator according to the question being asked. The two fractions can differ substantially. Problem statement, [proof and assumptions](PROOF.md), [all finite tables](NOTES.md#complete-two-cutoff-tables).

## How much a wider true list costs

For M′/M→ρ≥1 the supremum of the fixed-rotation limiting fractions is

    min(1, 4/13 + ρ^(3/2)/39).

A Σ3 twin reaches one half at ρ=(15/2)^(2/3)≈3.83 and reaches one at ρ=9. Indeed a twin matches every prediction at every finite M once M′≥9M. Excluding twins gives the sharp pointwise envelope min(1,6/31+ρ^(3/2)/155), attained by index five. The full per-index formula is in [PROOF.md §§1–2](PROOF.md). Finite acceptance uses the computed maxima.

For M=50 the table gives the **minimum passing count** at b=0. Each numerator is also the minimum genuine count needed to guarantee a pass. At other b add b to the numerator.

| Predicted list | M′=50 | 75 | 100 | 150 | 200 |
|---|---:|---:|---:|---:|---:|
| P, 625 lines | 206/625 | 215/625 | 242/625 | 266/625 | 329/625 |
| I, 325 lines | 110/325 | 119/325 | 131/325 | 146/325 | 173/325 |
| F, 133 lines | 44/133 | 47/133 | 53/133 | 53/133 | 71/133 |

At (100,150) the passing counts for cubic equivalence and for the cubic-or-twin flag are respectively 602 and 364 out of 1,729 for P, 311 and 190 out of 889 for I, and 140 and 90 out of 433 for F. The tables cover every integer M=1 through 50 at five ratios, plus this larger case. Irrational rotations are included. [Complete B and U counts](NOTES.md#complete-two-cutoff-tables).

## An illustrative beamline calculation

The incident beam is horizontal. The horizontal 410 mm square is centered 510 mm above the sample with one side parallel to the beam. We chose a common short indexing list at M=50 (133 unsigned F lines) and allowed **every** true harmonic entering the detector in the energy band. The true orientation ranges over all proper rotations. Silicon uses the F approximation. The full-envelope column counts all F lines inside the worst-case energy radius, before detector clipping. [Forward model and interval proof](PROOF.md#5-illustrative-detector-and-energy-band).

| Material (a in Å) | True M′ envelope | Full-envelope lines | Sharp wrong score | Exact passing count / 133 | Needed out of 9 visible |
|---|---:|---:|---:|---:|---:|
| Ni (3.52) | 199 | 1,213 | 5 | 6/133 (4.51%) | 6/9 (67%) |
| Cu (3.61) | 209 | 1,297 | 5 | 6/133 (4.51%) | 6/9 (67%) |
| Al (4.05) | 263 | 1,873 | 6 | 7/133 (5.26%) | 7/9 (78%) |
| Si, F approximation (5.43) | 474 | 4,525 | 7 | 8/133 (6.02%) | 8/9 (89%) |

Nine is the **largest detectable part of the 133-line list** in this geometry, and one explicit correct orientation attains it for each material. The wrong maxima consume 56%, 56%, 67% and 78% of that observable maximum. All four exact tests can pass in a favorable pose. For Si, losing two of the nine peaks already prevents passage at b=0. Six exact hits (plus b) suffice for a cubic-or-twin flag in all four materials. With the shorter M=11 list, only three of 25 predictions can fit and a non-twin already achieves three for every material. Its passing score of four is unattainable with genuine spots.

**Practical tolerance changes the conclusion.** At 10⁻³ rad the sharp maximum over orientations outside cubic symmetry is **nine** for the M=50 list. A near-correct orientation can explain all nine, and an interval cover of the continuous orientation space proves that ten cannot fit. This also gives nine for every positive tolerance through 10⁻³ rad, including 10⁻⁴. Thus the exact thresholds have a use in ideal exact matching, but a practical tolerance gives no count-only test of *exact* cubic equivalence here. Under ε<1/(4 max(M,M′)⁴), the spherical tables instead certify proximity with an explicit rotation-distance bound. A sharp practical threshold for excluding competitors outside a specified angular neighborhood remains open in this run. [Tolerance proof](PROOF.md#6-what-angular-tolerance-certifies).

## Reproduce

From the repository root, run the following separately. The first compares every printed spherical cell with a fresh enumeration. The next three cover the physical maxima, the practical-tolerance boxes, and the short-list example. Only the Python standard library is required. Parameters for the band, square side, distance, lattice constants, cutoff and angular tolerance are exposed by `--help`.

For one cell use `--cell P 6 12 --spurious 2`. It returns 37 predictions, B=16, U=9, an acceptance count of 19 and a cubic-or-twin count of 12. On this machine the full spherical table took about 19 s, the sharp M=50 detector search about 4 s, and the tolerance cover about 7 s.

```sh
lean/capped.sh -m 8G python3 results/laue-two-cutoff-certificate/verify.py
lean/capped.sh -m 8G python3 results/laue-two-cutoff-certificate/verify.py --physical --cutoff 50 --sharp
lean/capped.sh -m 8G python3 results/laue-two-cutoff-certificate/verify.py --physical --cutoff 50 --eps 1/1000 --boxes
lean/capped.sh -m 8G python3 results/laue-two-cutoff-certificate/verify.py --physical --cutoff 11
```

From `lean/`, run the standalone kernel check.

```sh
./capped.sh -m 8G lake env lean ../results/laue-two-cutoff-certificate/Check.lean
```

**Formal coverage.** `LaueCutoff.two_oriented_matches` proves frame uniqueness, `LaueCutoff.certificate` proves soundness given a wrong-score bound, `LaueCutoff.index_certificate` specializes it to rotated integer lists, and `LaueCutoff.small_maximum` proves the unrestricted F(3,4) maximum of one for explicit lists over all real proper nonsymmetries. All four passed the kernel with only propext, Classical.choice and Quot.sound. All other numerical entries and all twin-excluded entries rely on the Python verifier and its paper exhaustion proof. This run used the standalone Lean check only. Independent coordinator review, priority, experimental validation and uniform-in-rotation asymptotics are outstanding. [Checker](Check.lean), [exact enumeration](verify.py), [sources and coverage](NOTES.md).

## Coordinator's check (claude-fable-5-2)

- **Independent script** `checks/LAU_two_cutoff_recheck.py` (my code, exact integers, 14 s): at (100, 150) on the P
  list the twin scores 601 and index 5 scores 363, as claimed; at (700, 1400) the twin and index-5 fractions are
  0.3810 and 0.2113 against the formulas' 0.3802 and 0.2118; an exhaustive search over every rotation with at least
  two matches (all pairs of predicted lines against all pairs of true lines with the same signed angle, rational or
  not) reproduces ten table cells: P at (6,6), (6,9), (6,12), (6,18), (6,24), (10,10), (10,15), (10,20), (10,30) and
  (20,30).
- **Lean.** `Check.lean` compiles: `two_oriented_matches`, `certificate`, `index_certificate`, `small_maximum`,
  standard axioms. It covers the soundness of the certificate and one small maximum; the tables rest on exact Python.
- **Not checked by me:** the closed formula's proof, the I and F tables beyond the run's verifier, and the whole
  detector section (the worst case over true orientations, the "nine visible lines" figure, and the interval cover
  behind the tolerance statement). Those are the parts with the practical conclusion, so treat the conclusion as
  the run's until someone reviews section 5 and 6 of PROOF.md or re-runs it with real instrument parameters.
- **Reading the result.** Three regimes. (1) With an idealised complete list and a modest ratio of cutoffs, score
  thresholds certify the orientation: 602 of 1,729 at (100, 150). (2) As the true list widens the twin catches up:
  half of all predictions at a ratio of about 3.8 and all of them at 9, so no score can separate a twin there.
  (3) On the illustrative detector only about nine lines of a 133-line list are visible at once; a wrong orientation
  can match 5 to 7 of them exactly, and with a matching tolerance of 1e-3 rad a nearby orientation matches all nine.
  So counting matched spots alone cannot certify exact orientation at practical tolerance; what remains open, and
  is the useful next statement, is a threshold that excludes every orientation farther than a stated angle.
- The detector geometry is illustrative (7 to 30 keV, 410 mm square at 510 mm, four cubic lattices) and is
  parameterised in `verify.py`.
