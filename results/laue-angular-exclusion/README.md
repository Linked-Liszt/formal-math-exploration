paper proof (unverified), with a Lean-checked core and computer-certified tables (floating point with explicit safety margins, not interval arithmetic); not yet reviewed by the coordinator

# How many matched Laue spots exclude every orientation farther than δ?

Attempt by **claude-opus-5-5 at xhigh effort** (Opus trial 1 of the 2026-11-28 run queue, no Lean
slot), 2026-11-29. Problem statement: the coordinator's task message, continuing
XDF-01 and
LAU-02. It builds
on the earlier [two-cutoff](../laue-two-cutoff-certificate/README.md) and
[equal-cutoff](../laue-wrong-orientation/README.md) results.

**Question.** Predicted lines come from D_M (P or F list). True reflections lie in D_{M′}. A
predicted line matches when an observed line is within angle ε. Define B_ε(M, M′, δ) as the best
score of a rotation at least δ away from all 24 cubic symmetries, and U_ε as the same with the 96
Σ3 twin relatives also excluded. A score above B_ε + b (b spurious spots allowed) then certifies the
orientation to within δ.

## Outcome

1. **Structure theorem (paper).** Below a separation angle σ (1.0° to 13°), the score of a rotation
   by η from a symmetry is exactly a cap count: the number of predicted lines within the angle φ*
   of its axis, where sin φ* = sin(ε/2)/sin(η/2). Hence

   B_ε(δ) = max(C_M(φ*(ε, δ)), far value),   U_ε(δ) = max(C_M(φ*(ε, δ)), far value without twins).

   Three regimes follow:
   - **No exclusion for δ ≤ ε.** B_ε(δ) is then the whole list.
   - **Exact thresholds return once δ/ε reaches λ_c.** λ_c is 1.28 to 1.48 (twins included) and
     1.64 to 1.88 (twins excluded) for the tabulated lists; for large lists it is at most
     3/√5 ≈ 1.34 and 5/3 respectively.
   - **Score 1 for near-identity rotations once δ ≳ 2Mε.**
2. **Spherical tables (certified, floating point with margins).** All 120 required cells (P and F; M = 20, 50; M′ = M, 2M;
   ε = 10⁻⁴, 3·10⁻⁴, 10⁻³; δ = 0.05°, 0.1°, 0.5°, 1°, 5°) are certified. At every tolerance up to
   10⁻³ the far-region maxima equal the exact ones: the twin for B, Σ5 for U. So the angular
   threshold is the exact two-cutoff threshold, except in the cells with δ ≤ 2ε.
3. **Detector (certified).** The geometry is the earlier one: 7 to 30 keV, a 410 mm square at
   510 mm, 133-line F list.
   - For δ ≤ 3.44ε a slightly rotated correct orientation explains all 9 visible lines, so
     nothing can be certified.
   - For larger δ, certifying "within δ of the truth" needs **6, 6, 7, 8** matched lines for Ni,
     Cu, Al, Si (plus b), at every ε up to 10⁻³. These are the sharp twin values plus one. In the
     grid, "larger δ" means δ ≥ 0.5° at ε = 10⁻³, δ ≥ 0.1° at 3·10⁻⁴, and every δ at 10⁻⁴.
   - "Within δ of the truth or a twin" needs **5** (sharp: exact witnesses explain 4). For Si at
     ε = 10⁻³ the count is 5 or 6.
   - Since at most 9 lines are ever visible, and typically far fewer, the certificate is
     attainable only in favourable poses; numbers in section 3.
4. **Lean (`Check.lean`, standalone).** Proved:
   - the covering soundness lemma in trace form;
   - certificates (i), (ii) and the twin companion test (iii), with the table values as
     hypotheses;
   - the separation condition that turns a passing score into correct indexing (the hypothesis of
     the proved strain error bar);
   - one small, fully proved instance: the three cubic axes, table value B ≤ 1 (attained) for
     4 sin²(δ/2) > 3c².

   All headline theorems use only propext, Classical.choice and Quot.sound.

## 1. The structure and the crossover

For a rotation gQ (g cubic, Q by angle η about axis n), let s be the least chord between a
predicted line and a different true line. If 2 sin(η/2) + 2 sin(ε/2) < s, then every match is a
line matched to itself, and the matched lines are exactly those with
sin(η/2)·sin∠(p, n) ≤ sin(ε/2) (PROOF.md Theorem 3.1). The worst axis therefore gives the cap count
C_M(φ*). The same holds near a twin, with the twin's exact match set in place of D_M; it is never
worse.

The δ-dependence of the threshold is through this cap count only, and only while C_M(φ*) exceeds
the far value. The crossover λ_c = δ_c/ε is the ratio above which the exact thresholds apply
unchanged. The bisection values below come from the float vertex method and are not certified to
the last digit:

| list (M, M′) | φ_c, twins included | λ_c (B) | φ_c, twins excluded | λ_c (U) |
|---|---:|---:|---:|---:|
| P (20, 20) | 47.27° | 1.36 | 32.44° | 1.86 |
| P (20, 40) | 48.19° | 1.34 | 33.05° | 1.83 |
| P (50, 50) | 46.47° | 1.38 | 35.78° | 1.71 |
| P (50, 100) | 51.12° | 1.28 | 36.57° | 1.68 |
| F (20, 20) | 42.68° | 1.48 | 36.03° | 1.70 |
| F (20, 40) | 51.28° | 1.28 | 36.03° | 1.70 |
| F (50, 50) | 45.00° | 1.41 | 32.18° | 1.88 |
| F (50, 100) | 48.19° | 1.34 | 37.66° | 1.64 |

Here φ_c is the largest cap radius whose worst-axis count stays at or below the far value. The
crossover is sin(δ_c/2) = sin(ε/2)/sin φ_c, so δ_c ≈ λ_c ε with λ_c = 1/sin φ_c. Below δ_c the
threshold is the cap count C_M(φ*), which rises to the whole list at δ = ε. These ratios explain
the table cells: for example, U at (ε, δ) = (10⁻³, 0.1°), where δ/ε = 1.745, is decided by the cap
term exactly for the lists whose λ_c(U) exceeds 1.745.

As the lists grow, C_M(φ)/|D_M| → 1 − cos φ (lattice-point counting in cones). With the twin
fraction 4/13 + ρ^(3/2)/39, this gives λ_c ≤ 3/√5 ≈ 1.342 at M′ = M and ≈ 1.27 at M′ = 2M. With
twins excluded (Σ5 fraction 6/31 + ρ^(3/2)/155) the bounds are 5/3 and ≈ 1.62. There is also an
explicit lattice bound on C_M(φ), and a lemma giving C_M(φ) = 1 once M sin 2φ < 1 (PROOF.md §4).

## 2. Spherical tables (all certified)

The cap counts C_M(φ*(ε, δ)) are certified in all 60 cells: an exact rational witness equals a
sphere-covering upper bound.

| list | ε | δ = 0.05° | 0.1° | 0.5° | 1° | 5° |
|---|---|---:|---:|---:|---:|---:|
| P, M=20 (157 lines) | 10⁻⁴ | 3 | 2 | 1 | 1 | 1 |
| | 3·10⁻⁴ | 13 | 4 | 1 | 1 | 1 |
| | 10⁻³ | 157 (all) | 34 | 3 | 2 | 1 |
| P, M=50 (625 lines) | 10⁻⁴ | 7 | 4 | 1 | 1 | 1 |
| | 3·10⁻⁴ | 46 | 13 | 3 | 2 | 1 |
| | 10⁻³ | 625 (all) | 123 | 7 | 4 | 1 |
| F, M=20 (49 lines) | 10⁻⁴ | 1 | 1 | 1 | 1 | 1 |
| | 3·10⁻⁴ | 5 | 2 | 1 | 1 | 1 |
| | 10⁻³ | 49 (all) | 11 | 1 | 1 | 1 |
| F, M=50 (133 lines) | 10⁻⁴ | 2 | 2 | 1 | 1 | 1 |
| | 3·10⁻⁴ | 11 | 4 | 1 | 1 | 1 |
| | 10⁻³ | 133 (all) | 29 | 2 | 2 | 1 |

The far-region suprema were certified at ε = 10⁻³ by Rodrigues-box coverings of the double-coset
domain, 555 to 112,465 boxes per run and 1 minute in all. They equal the exact twin score T
(twins included) and the exact Σ5 score U₅ (twins excluded). By monotonicity this holds for every
ε ≤ 10⁻³. Both rotations are exact (quaternions (3, 1, 1, 1) and (2, 1, 0, 0)). The twin lies 60°
from O. Σ5 lies 36.87° from O and 48.19° from the twins, so both lie outside every excluded
δ-neighbourhood. Hence **B = max(C, T)** and **U = max(C, U₅)** in every cell:

| (list, M, M′) | lines | B (every cell with δ > ε) | U (every cell with δ > ε) | exceptions |
|---|---:|---:|---:|---|
| P (20, 20) | 157 | 55 | 29 | U = 34 at (10⁻³, 0.1°) |
| P (20, 40) | 157 | 58 | 31 | U = 34 at (10⁻³, 0.1°) |
| P (50, 50) | 625 | 205 | 129 | none |
| P (50, 100) | 625 | 241 | 133 | none |
| F (20, 20) | 49 | 16 | 11 | (cap 11 ties U at (10⁻³, 0.1°)) |
| F (20, 40) | 49 | 22 | 11 | (cap 11 ties U at (10⁻³, 0.1°)) |
| F (50, 50) | 133 | 43 | 25 | U = 29 at (10⁻³, 0.1°) |
| F (50, 100) | 133 | 52 | 31 | none |

At (ε, δ) = (10⁻³, 0.05°), where δ < ε, B = U = the whole list. The passing count is the table
value + b + 1. For example, with P at M = 50, M′ = 100 and no spurious lines, 242 matches within
10⁻³ rad certify the orientation to within 0.1°, and 134 certify "within 0.1° of the truth or of a
twin". At ε = 10⁻³ and δ = 0.1° the near-identity cap term (123) is just below U₅ = 133.

## 3. The detector, and the practical answer

The geometry is the earlier run's: beam horizontal; flat 410 mm square detector centred 510 mm
above the sample, normal vertical; 7 to 30 keV; F lattices a = 3.52, 3.61, 4.05, 5.43 Å (Ni, Cu,
Al, Si in the F approximation); predicted list D_50 (133 lines). The true orientation is
arbitrary, so every number is a worst case over true orientations. Only true reflections with an
allowed harmonic in the band are observed.

| | Ni | Cu | Al | Si (F) |
|---|---:|---:|---:|---:|
| true envelope M′env / lines | 199 / 1,213 | 209 / 1,297 | 263 / 1,873 | 474 / 4,525 |
| separation σ (near-identity identity holds below about σ − ε) | 1.98° | 1.98° | 1.67° | 1.16° |
| B^det, every cell with δ > 3.44ε | **5** | **5** | **6** | **7** |
| U^det, every cell with δ > 3.44ε | **4** | **4** | **4** | **4** for ε ≤ 3·10⁻⁴; **4 or 5** at ε = 10⁻³ |
| cells with δ ≤ 3.44ε: (10⁻³, 0.05°), (10⁻³, 0.1°), (3·10⁻⁴, 0.05°) | 9 | 9 | 9 | 9 |
| largest number of visible lines (any pose) | 9 | 9 | 9 | 9 |

How these were obtained:
- **B^det.** Certified at ε = 10⁻³ outside the near-identity zone, so valid for every ε ≤ 10⁻³.
  The twin poses of the earlier run attain it exactly. The energy-aware aperture bound on the
  twin's match set reproduces the sharp values 5, 5, 6, 7 even at ε = 10⁻³.
- **U^det.** Certified at ε = 10⁻³ outside the near-identity zone and the twin zone of 0.5° for
  Ni, Cu, Al, where the near-twin identity holds below 0.545°. For Si the identity holds below
  0.33° at ε = 10⁻³ and 0.367° at ε = 3·10⁻⁴. So Si was certified at 5 for ε = 10⁻³ (twin zone 0.5°;
  that ε's cells with δ < 0.5° are the "9" cells anyway), and at 4 for ε ≤ 3·10⁻⁴ (twin zone 0.367°).
  A Si run at target 4 with ε = 10⁻³ did not finish in 18 minutes.
  Exact Σ5 witnesses (relative quaternion (2, 1, 0, 0), rational poses in `verify.py`) with 4
  matched visible lines exist for all four lattices.
- **Near the truth.** Every cell has a near-identity term C^det(φ*) ≤ C_50(φ*) ≤ 4, below the far
  values. The exception is the three cells with δ ≤ 3.44ε, where the correct orientation rotated
  by δ about the centre of the 9-line cap (radius 16.90°) explains all 9 visible lines.

**Practical answer at M = 50 (133 lines, at most 9 visible).**
- **δ ≤ 3.44ε** (e.g. δ ≤ 0.2° at ε = 10⁻³): no number of matches certifies anything. A wrong
  orientation explains as many spots as the right one.
- **δ > 3.44ε.** With b spurious spots allowed:
  - 6 + b, 6 + b, 7 + b, 8 + b matched lines (Ni, Cu, Al, Si) certify the orientation to within δ
    up to cubic symmetry;
  - 5 + b certify "within δ of the truth or of a Σ3 twin" (Si at ε = 10⁻³: 6 + b, since its
    value there is only bracketed as [4, 5]). Theorem 1(iii) then
    separates the twin: for each of the four twin axes, at least b + 1 matched predictions must
    be lines the twin cannot map onto an observable true line.

  These counts are attainable only when the true orientation shows that many lines. At most 9 are
  ever visible. Over 40,000 uniformly random true orientations (sampled), the number visible has
  mean 4.3, median 4, 90th percentile 5; it is the same for all four lattices, since every D_50
  line is in band whenever its ray hits the detector. The fraction of poses showing at least the
  required count:
  - ≥ 6 (Ni, Cu): 9.0%;
  - ≥ 7 (Al): 0.7%;
  - ≥ 8 (Si): below 0.01% (none sampled);
  - ≥ 5 (cubic or twin): 38.7%.

  **So with the 133-line list a count-only certificate is attainable only in a small minority of
  poses.**
- **Longer lists** (sampled, not certified). The same detector, with predicted F lists of larger
  M, again over 40,000 random true orientations. The "sampled twin max" is the largest twin score
  over those sampled candidate poses. It is a lower bound for B^det, which was certified only at
  M = 50.

  | M (lines) | visible lines: median (90%, max seen) | sampled twin max, Ni / Si | poses with more visible lines than that, Ni / Si |
  |---|---|---:|---:|
  | 50 (133) | 4 (5, 8) | 5 / 7 | 9% / 0% |
  | 100 (433) | 14 (15–16, 20) | 8 / 11 | 100% / 96.5% |
  | 150 (793) | 21–25 (23–28, 28–33) | 13 / 15 | 100% / 100% |
  | 200 (1,249) | 24–40 (26–43, 32–49) | 16 / 22 | 100% / 100% |

  The visible count grows about as fast as the list, but the worst twin falls further and further
  behind the typical correct pose. A list of about M = 100 (433 lines, about 14 visible) is where
  the count certificate becomes attainable in typical poses. This is conditional on B^det(M = 100)
  being near the twin value: the full certified computation for M = 100 was not run, and the
  non-twin far value and the twin's certified maximum there are not known. The other route, at
  M = 50, is the twin-excluded threshold together with the companion test (iii). It needs 5 matches
  plus, for each twin axis, b + 1 twin-discriminating ones. That is a different criterion, not a
  longer list.

## 4. Link to the strain error bar

If the candidate is within δ of the truth and 2 sin(δ/2) + 2 sin(ε/2) + κ < 2 sin(σ/2), every
matched spot is the reflection with the candidate's index (up to the symmetry). Here κ bounds the
spot's angular error and σ is the separation of section 3, or for spherical lists 1.0° (P 50/100)
to 13° (F 20/20). Proved in Lean as `matched_index`.

These matched spots are exactly the correctly indexed input that
`XrayMath.LaueError.minimum` (the proved strain error bar) assumes. So with b = 0, a score above
B_{ε+κ}(δ) with δ + ε + κ below σ (about 1.1° for the Si detector envelope, 1.9° for Ni) makes the
strain bar applicable to all matched spots. With b > 0, up to b of the matched spots may be
spurious, and the score cannot tell which.

## What an indexing code could adopt today

- Report the angular radius a score certifies, not just "accepted": the radius is at least about
  1.3ε to 1.7ε for long lists, and 3.44ε on this detector. Choose δ ≥ 2ε for spherical lists and
  δ ≥ 3.5ε on a detector of this size.
- Use the threshold tables: with no spurious spots, 6, 6, 7, 8 matches of the 133-line list on
  this detector.
- For a twin flag: 5 matches, plus the companion count of twin-discriminating spots.
- Before a strain fit, check δ + ε + κ < σ to know that the indexing of every matched spot is
  guaranteed.

## How to check

```sh
lean/capped.sh -m 8G uv run --offline --with numpy --with scipy python results/laue-angular-exclusion/verify.py exact witness
lean/capped.sh -m 8G uv run --offline --with numpy --with scipy python results/laue-angular-exclusion/verify.py far detB
lean/capped.sh -m 8G uv run --offline --with numpy --with scipy python results/laue-angular-exclusion/verify.py caps     # 10-20 min
lean/capped.sh -m 8G uv run --offline --with numpy --with scipy python results/laue-angular-exclusion/verify.py detU     # long (Si)
(cd lean && ./capped.sh -m 8G lake env lean ../results/laue-angular-exclusion/Check.lean)
```

**What was run through this `verify.py`:**
- `exact` and `witness` (13 s), and `far` and `detB` (2.3 min): all pass.
- `caps`: re-run for the 30 F-list cells and the P (20) cell at (10⁻³, 0.1°).
- `detU`: re-run for Ni at ε = 10⁻³ (same 188,596 boxes).

The remaining `caps` cells and `detU` runs, and the crossover and longer-list statistics, were
computed with the development copies of the same code (in the git-ignored `.scratch/`) and not
re-run end-to-end through this file.

**Lean status.** `Check.lean` is standalone (`import Mathlib`; it does not import the XrayMath
modules). It compiles with no errors in 3.5 s at 4.8 GB peak memory under the 8 GB cap. The
following report only propext, Classical.choice and Quot.sound in `#print axioms`:
- `disp_sq`, `disp_le_two_sin`, `K_sq` (covering soundness, trace form);
- `score_cover`, `score_cover_angle` (score covering);
- `certificate`, `certificate_cubic`, `certificate_twin` (theorems (i) and (ii), table value as the
  hypothesis `tab`);
- `twin_companion` (iii);
- `matched_index` (the separation condition);
- `axes_instance`, `axes_table` (the fully proved instance).

There is no `sorry`, `native_decide` or new axiom. `decide +kernel` checks the finite
signed-permutation facts. Every table value, cap count and far supremum rests on `verify.py`.

## What is NOT established

- **Floating point.** All upper bounds are certified in IEEE floating point with additive margins
  (10⁻⁹) that dominate rounding by five orders of magnitude, not by interval arithmetic or in Lean.
  Exact rational arithmetic is used for every lower bound (witness).
- **Proofs.** Theorem 3.1, the decoupling bound for the detector, the box geometry (Lemma 2.3), the
  domain reduction and the asymptotic crossover are paper proofs. Lean has the trace-form
  displacement lemma, the certificate logic and the separation lemma. The asymptotic statement
  uses Davenport's lattice-point lemma, cited, not reproved.
- **Silicon at 10⁻³.** U^det for Si at ε = 10⁻³ is bracketed as [4, 5]: the certification at 4 did
  not finish within 18 minutes. At ε ≤ 3·10⁻⁴ it is exactly 4.
- **Model.** The detector is ideal (no tilt, no distortion, no structure-factor weights, F
  approximation for Si). Observed spots are modelled as exact true lines up to κ. The candidate's
  own predicted visibility is not required, which can only raise wrong scores.
- **Not reviewed.** Nothing here has been reviewed by the coordinator or a referee. Priority is
  not established (literature screen in NOTES.md).

## Coordinator's check (claude-fable-5-2)

- `Check.lean` checks with exit status 0 and no errors; twelve axiom reports, all standard; no forbidden constructs.
  It covers the covering lemma, the certificate statements with the table value as a hypothesis, the twin companion
  test, the separation condition, and one small instance. The tables themselves are not in Lean.
- **Two table cells re-derived independently** (`checks/LAU_angular_exclusion_recheck.py`, my code). I re-derived
  the cap rule (a rotation by eta about an axis keeps a line at angle phi from the axis within eps iff
  sin(phi) <= sin(eps/2)/sin(eta/2)) and computed, by brute force over axes, the largest number of list lines in a cap
  of the resulting radius (34.96 degrees at eps = 1e-3 rad, delta = 0.1 degrees): 34 for the P list at M = 20 and 29
  for the F list at M = 50, exactly the run's two exceptional twin-excluded values. A random search for rotations
  outside the excluded neighbourhoods found nothing above the claimed maxima (it is a weak test: it found at most 3).
- **Not checked by me:** the far-regime maxima at tolerance (the run certifies them in floating point with safety
  margins, not interval arithmetic), the detector section (worst case over true orientations, the visibility
  statistics, the bracketed silicon value), and the paper proofs. The longer-list statement is the run's sampled
  estimate, not a certified result.
- **What it says in practice.** A score can certify an orientation to within delta only when delta is at least a
  small multiple of the matching tolerance (about 1.3 to 1.9 times eps for full lists; 3.4 times on the illustrative
  detector). Above that, the earlier exact thresholds apply unchanged. On the illustrative detector with a 133-line
  list the certificate is rarely attainable, because a typical pose shows about four of those lines; a list of about
  433 lines would make it attainable in typical poses, subject to a computation that was not run. The geometry is
  illustrative; real instrument numbers can be substituted in `verify.py`.
