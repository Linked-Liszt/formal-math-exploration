# Notes: phantom grains (EXP-01), per-pattern certificate (TRF-02), Laue spot X-rays (TRF-03)

claude-opus-5-5, run R7 of the 2026-11-28 queue, 2026-11-29. No Lean slot: standalone `Check.lean`.

## Sources read, and what they say

- **Lead EXP-01** (written 2026-11-29 by a search agent, unverified). Claims: limits 9/27, 15/27, 19/27,
  21/27 for 1–4 twin variants; 5/9 for a Σ9 pair; "no set of Σ3 relatives exceeds 7/9"; the bound
  `c ≤ 1 − (26/27)∏ι_p`; finite counts from `checks/EXP_phantom_coverage.py`. Its proof sketch
  (rank-one reduction mod p, tangent lines, interior points) is correct and is completed in PROOF.md §§2,
  4. Differences: (i) "no set of Σ3 relatives exceeds 7/9" is trivial as worded (there are exactly four
  Σ3 classes); the meaningful version is the domination lemma (PROOF Lemma 2.2), which covers every
  3-power index and holds exactly at every cutoff; (ii) the lead's heuristic for mixed k = 4 sets
  ("three twins plus one Σ5 give about 0.76") is right: exactly 637/837 = 0.7611; (iii) the lead's table
  at M = 100 agrees with ours for P and F (577/955/1207/1333 and 139/227/289/325 of 433); the I list,
  which the lead did not compute, is 295/491/621/685 of 889; (iv) the lead's claim "a second-order twin
  of a parent present with all four twins scores only 1/3" is confirmed (exactly 1/3), and the reason is
  the domination lemma.
- **Lead TRF-02** (unverified). Proposes a branch-and-bound certificate. Checked against the primary
  source for the nearest Laue method, Seret et al., J. Appl. Cryst. 55 (2022) 1085–1096,
  doi:10.1107/S1600576722006021, full text read via the Europe PMC REST API
  (`https://www.ebi.ac.uk/europepmc/webservices/rest/PMC9533744/fullTextXML`, 2026-11-29; the publisher
  and PMC pages refused scripted access). DBB: orientation space split into branches around dictionary
  orientations; §2.3.1 matches an expected reflection to a detected spot when their normal-vector
  distance is below the sum of the "branch looseness distance" (an upper bound on how far any unit vector
  can move within the branch) and the spot uncertainty, i.e. exactly the cell lemma; candidates are
  built from N strongest expected reflections; §2.4 selects candidates by the number of newly explained
  spots ΔS against an empirical fraction f_thr = 1/4 of earlier ΔS values. No statement that every
  orientation above a score lies in the returned set, and no twin or phantom discussion in the text
  (searched for "twin", "ghost", "global", "exhaust"). The cell lemma is Hartley and Kahl, Int. J. Comput.
  Vis. 82 (2009) 64–79 (abstract records at `https://lup.lub.lu.se/record/1311470`, 2026-11-29);
  consensus maximization with guaranteed outlier removal is Parra Bustos and Chin (ICCV 2015,
  `https://cs.adelaide.edu.au/~aparra/papers/parra15_iccv.pdf`, search record only). Searches
  (2026-11-29): "globally optimal crystal orientation indexing branch and bound guarantee EBSD OR Laue OR
  3DXRD rotation search certificate", "Hartley Kahl global optimization through rotation space search",
  "Seret dictionary branch bound superimposed Laue". Found nothing that certifies the complete list of
  orientations above a count for a diffraction pattern. Not checked: citing papers of DBB (no citation
  graph access), EBSD dictionary-indexing literature beyond the search above, 3DXRD codes' source.
- **Lead TRF-03** (unverified). Its exact-rank claims were re-derived (PROOF §10 and README) and checked
  in `verify.py` F. Heppes (1956) and Rényi (1952) were not re-read; the k + 1 count is quoted, not
  re-proved.
- **Acceptance criteria of indexing codes** (for the practitioner section):
  - LaueTools (BM32): source of `LaueTools/indexing_batch.py` and `matchingrate.py` read from the public
    repository (`https://github.com/BM32ESRF/lauetools`, raw files fetched 2026-11-29; last commit touching
    `indexing_batch.py` 2026-10-29). The matching rate is 100 × (number of experimental–simulated spot
    pairs within the angular tolerance) / (number of simulated spots). Defaults in `indexing_batch.py`:
    `MATCHINGRATE_ANGLE_TOL` 0.2°, `MinimumMatchingRate` 5 (%) to accept a previous matrix,
    `MinimumNumberMatches` 10, `MATCHINGRATE_THRESHOLD_IAL` 2 (%), refinement tolerances 0.2, 0.15, 0.1°,
    `nbGrainstoFind`. `indexingSpotsSet.py` (comment near line 79): for the next grains, the spots
    already indexed are removed from the list. So LaueTools indexes successively with spot exclusion.
  - LaueGo/Euler: public pages state a "max angle between peak & hkl" tolerance; I did not
    find a documented count or rate threshold (software documentation, search results only).
  - DBB: f_thr = 1/4 on newly explained spots, Δn_thr = 4 in the simulations (Seret et al. §§2.4, 3).
  - LaueNN, LaueMatching: not checked in detail (search results only).

## What was computed, and how (all in `.scratch/laue-phantom/`, git-ignored; reproduced by `verify.py`)

- Limits. Two independent engines: (a) numpy enumeration of all primitive residues mod 81 and mod 25
  (`limit.py`, `search_limit.py`), which scores index-9 classes directly; (b) a pure-Python p-adic
  refinement tree (`limit_tree.py`, used in `verify.py`), which refines a residue only while some
  valuation is undetermined. Both give L(s) equal to the closed formula of WO §2 (s ≤ 35), the twin
  values, and the same extremal ranking for k ≤ 4 (engine (a) with index-9 classes included: 71, 858,
  9,291 configurations, 21 s; engine (b) in `verify.py` after the domination cut: 1, 9, 3,009 orbits,
  about 40 s; a pure-Python run of engine (b) with index-9 classes included took 310 s and agreed).
- Finite maxima. `finite.py`/`run_finite.py`/`run_small.py`, ported into `verify.py --finite`. The
  first version of my branch and bound had an unsound pruning rule (it bounded later members by the
  current member's gain); it was found by reading the code, fixed, and all tables were recomputed. An
  exact all-rotation residual routine (signature intersection) exceeded 6 GB on the 625-line list and
  was replaced there by the seed-based residual bound (`residual_gain`).
- Scenario search: phantoms of index ≤ 13 relative to the parent for present sets {P, T1} and
  {P, T1, …, T4}; maximum 1/3 in both (a first attempt including index ≤ 27 exceeded 30 minutes because
  of index-81 relatives and was stopped).
- Detector statistics: `detector.py`, `detector2.py` (exact rational poses with entries up to 1000,
  random; 100,000 poses at M = 50, 20,000 at M = 100, Ni and Si F lattices).
- Certificate experiments: `cert.py`, `pattern.py`, `exp_cert.py` (numpy), ported to
  `verify.py --cert` (65 minutes). A first run used `τ = 4` at M = 100 as well; with about 14 spots per
  grain this listed dozens of false regions (single wrong orientations reach 4–5 matches; twins about
  4.5 on average) and was slow (77 s for two grains), so M = 100 uses `τ = 7`. A first version also
  counted grains with fewer than `τ` visible spots as "not found"; they are legitimately absent from the
  list, and the check was corrected.

## Lean

`Check.lean` (standalone, `import Mathlib`): 28 s, peak RSS 6.3 GB under the 8 GB cap (dominated by
the nine `decide +kernel` count theorems; M = 100 alone takes about 15 s). The twin lemma is stated
without gcds (lines as "carries an allowed vector of squared length ≤ M"), and `shortBy_iff` proves the
equivalence with the first-allowed-harmonic height for primitive vectors. Dead ends: `unfold` does not
unfold `dotZ` inside `twinB` (use `simp only`); `(List.range n).map (fun n => (n : ℤ) - r)` elaborates
through a monadic coercion of the list (write `fun n : ℕ => ...`). The Rodrigues box lemma (AE Lemma 2.3)
was added in quaternion form after the main runs (`rodrigues_box`); the identification of `x ↦ q x q⋆`
with the rotation matrix used by `LaueCert` is not formalized.

## Not done

- The equidistribution lemma (WO §2) is used, not re-proved; nothing asymptotic is in Lean.
- c*(k) for k ≥ 5. Candidate for k = 5: four twins and a Σ5, `1 − (26/27)(3/13)(25/31) = 8931/10881 ≈
  0.8208`; not proved (the reduction leaves many more indices).
- Worst-case (certified) phantom scores on the detector: only sampled. A box covering over the phantom
  pose, as in AE §7, would give them.
- Tolerant unions in the far regime (not near an exact configuration): only the union bound.
- TRF-03 beyond the exact ranks: stability under blur (G1), linearisation error (G2), strain (G3).
