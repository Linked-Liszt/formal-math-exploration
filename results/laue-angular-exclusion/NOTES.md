# Notes: angular exclusion for cubic Laue indexing

claude-opus-5-5 at xhigh effort, 2026-11-29. Opus trial 1 of the run queue of 2026-11-28 (no Lean slot).

## Statement and sources read

- The task statement (score with tolerance ε; B_ε and U_ε as suprema outside δ-neighbourhoods of
  O and of O ∪ Θ; the certificates (i)–(iii)) comes from the coordinator's task message. The open
  question it continues is recorded at the end of `results/laue-two-cutoff-certificate/README.md`
  (coordinator's section, 2026-11-28: "a threshold that excludes every orientation farther than a
  stated angle") and in §6 of that run's PROOF.md, which ends: "A tolerance-sized neighborhood
  exclusion ... defines a different maximum."
- Read in full: `results/laue-wrong-orientation/` (README, PROOF, REVIEW),
  `results/laue-two-cutoff-certificate/` (README with the coordinator's section, PROOF, NOTES,
  verify.py, Check.lean), `results/laue-strain-error-bound/README.md`, and the leads LAU-02 and
  XDF-01. The definitions here reuse theirs: list heights, the detector model and the 9-line pose.
  LAU-02 (d) asked for a tolerance version of the form "explaining more than 1/3 + η within ε
  implies within O(ε) of a symmetry". The result here is the angular-neighbourhood form of that
  question, with an explicit dependence on δ/ε.
- Earlier numbers reused as inputs, each re-checked here:
  - Exact twin and Σ5 scores at the eight (M, M′) pairs: re-computed in integers (`verify.py`, section A).
  - The two-cutoff tables B and U: they agree with our exact twin and Σ5 counts.
  - The 9-line pose (quaternion (24576, 7235, 4685, −8625)): re-verified exactly, giving the same 9
    lines for all four lattices.
  - The bound "at most 9 visible": re-run with the earlier verifier (`--physical --cutoff 50
    --eps 1/1000 --boxes`, 37,961 boxes, tight) and independently by our pose covering, which
    gives ≤ 9 in 18,201 boxes.
  - The sharp twin physical maxima 5, 5, 6, 7: our energy-aware fit bound reproduces them.

## Literature and formalization check

Searches, topic-only:
- "Laue indexing orientation uniqueness angular tolerance misorientation threshold number of
  matched spots guarantee";
- "EBSD indexing pseudosymmetry twin misindexing bound number of bands angular tolerance proof".

Results seen:
- The dictionary branch-and-bound indexer (https://pmc.ncbi.nlm.nih.gov/articles/PMC9533744/):
  orientation branches of 2–4°, robustness tested on simulations, no guarantee.
- Laue indexing by optimal transport (https://arxiv.org/abs/2404.06478).
- The quasi-Laue neutron indexing paper (https://arxiv.org/abs/2610.35572): at 0.35° tolerance a
  random orientation indexes about two thirds of the peaks of a large cell; its acceptance cut is
  an empirical stopping rule.
- LaueMatching (https://journals.iucr.org/j/issues/2026/02/00/yr5159/).
- EBSD pseudosymmetry papers, all empirical or pattern-matching:
  - Nolze et al. (https://core.ac.uk/download/80776022.pdf);
  - the γ-TiAl application note
    (https://www.oxinst.com/learning/view/article/addressing-pseudo-symmetric-mis-indexing-in-the-ebsd-analysis-of-gamma-tial);
  - tetragonal ZrO2 dictionary indexing (https://arxiv.org/abs/2003.04476);
  - austenite–twin misorientations at 1° (https://arxiv.org/abs/1804.02506).

None of these states a score threshold that provably excludes orientations beyond an angle, or the
cap-count structure. The local catalogue `lit/labs/` was searched for Laue, indexing and
misorientation; it has no matching item. Mathlib has no orientation-indexing material. The local
Lean libraries under `lean/XrayMath/Laue*` cover identifiability and strain error, not scores.
This screen does not establish priority. Coincidence-site-lattice tolerances such as Brandon's
criterion concern grain-boundary classification, not indexing scores; they are not searched further.

## What was tried, and obstacles

1. **Uniform B&B over SO(3) with no near-symmetry theory.** This is impossible for small δ: near
   the identity the box size would have to resolve δ/ε to a fraction of a cap-count step. It is
   replaced by the exact identity of Theorem 3.1, which leaves only a 2-D cap-count problem on the
   sphere of axes.
2. **Bug found and fixed.** The first twin-exclusion test compared a quaternion cosine minus a chord
   with cos(η/2). That is valid but almost useless near 1, so boxes inside the twin neighbourhood
   were never excluded, and three U runs ended unresolved. The test now uses angles:
   ψ₀ + 2 arcsin(√3h/2) < η/2.
3. **Witness perturbation.** The first exact cap witnesses lost one line in two P50 cells (12 of 13,
   122 of 123), because the perturbation pointed at the centroid of the cap. Pushing the vertex
   towards the two defining caps recovered 13 and 123 exactly.
4. **Detector B&B cost.** The fit B&B on 30–70-line sets is expensive when it fails. Running it at
   coarse R-boxes (X ≈ 40 random lines) stalled. The final schedule is:
   - count first, which is vectorized;
   - then the clique bound;
   - then the fit only at half-width ≤ 5/6144, with caching and a superset rule.

   Near the twins X equals A(T) (70 lines for Ni). A first run excluded sets of more than 30 lines
   from the fit and could not finish; fitmax = 140 resolved it.
5. **Target 3 for the twin-excluded detector value (Ni).** Stopped after 6 minutes, unresolved. The
   exact Σ5 witness with 4 visible matches then showed that 3 is false.

## Coverage of the searches

- Spherical far suprema: 16 runs at ε = 10⁻³, 555 to 112,465 boxes each, all certified.
  Lists: P, F; M ∈ {20, 50}; M′ ∈ {M, 2M}; modes B and U.
- Cap counts: 60 cells, all certified (exact witness equals the covering bound).
- Detector, B: four materials at ε = 10⁻³ with targets 5, 5, 6, 7; all certified. Si took 248,401
  boxes.
- Detector, U, certified:
  - Ni, Cu, Al: target 4 at ε = 10⁻³, twin zone 0.5° (189k to 408k boxes, 1.7 to 3 min).
  - Si: target 5 at ε = 10⁻³, twin zone 0.5° (900k boxes, 8.7 min), and target 4 at ε = 3·10⁻⁴,
    twin zone 0.36679° (1.14M boxes, 11.6 min).
- Detector, U, not certified or stopped:
  - Ni: target 3 (stopped; false, by the Σ5 witness).
  - Ni: target 4 at (3·10⁻⁴, twin zone 0.1°). Unresolved because 13 boxes straddle the 0.1° sphere:
    the near-twin cap count jumps from 4 to 5 at φ ≈ 9.97°, just above φ* = 9.90°. This run is
    unnecessary because the near-twin identity (Corollary 3.3) holds out to η₂ = 0.585°.
  - Si: target 4 at ε = 10⁻³ (stopped at 18 min).
  - Si: target 5 at ε = 10⁻³, twin zone 0.32669° (stopped at 22 min; not needed, since the cells it
    would cover are 9 by the near-identity term).
- Witness search (physical, exact): for Ni, all rational relative rotations with quaternion entries
  0 to 5, not cubic and not index 3, 194 sign classes. The pose search is a pruned B&B and is not
  exhaustive. The best non-twin count was 4, reached by Σ5 (2, 1, 0, 0), Σ7 (2, 1, 1, 1) and
  others. The other materials used a selected list of low-index quaternions (README).

## Things a reviewer should check first

- The domain reduction (section 5 of PROOF.md). It uses both left and right cubic invariance. This
  is valid because the lists, and the detector score after a supremum over all true orientations,
  are invariant under O × O.
- The decoupling step of section 7 (the supremum over G_t absorbed into fit). In particular, the
  candidate's own predicted visibility is not required. That can only increase wrong scores.
- The floating-point margin argument. All upper bounds use IEEE doubles with additive margins of
  10⁻⁹ on chords and cosines. There is no interval arithmetic.
