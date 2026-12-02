# NOTES — run W4-C (19:08–19:50 CST, hard stop)

## Sources (what they say)

- Lead EXP-03 and `checks/EXP_log_lag_schedules.py` (exhaustive N ≤ 5 inside [0, r^K), r = 2 and φ).
- arXiv 2609.02645 (ESRF ID02 bunch-mode XPCS-Echo): web-search snippets only this run (no page fetched). The
  bunch spacing has a parameter Δ; Δ = 1 gives the Fibonacci sequence, Δ = 0.5 equally spaced bunches as in
  standard XPCS-Echo, Δ < 1 better ensemble averaging; aperiodic bunches extend the lag range and cut dose (five
  times lower than linear frames for a stearyl silica suspension). Search: "arXiv 2609.02645 XPCS-Echo bunch-mode
  data acquisition Fibonacci" (https://arxiv.org/pdf/2609.02645 listed; not opened). Consequence for the model:
  lags between bunches are differences of bunch start times (± bunch length), so the single-frame problem applies
  to bunch start times at long lags; within-bunch lags cover the shortest lags. Not checked: the exact formula
  for the Δ-modified sequence.
- JSR 2026 non-uniform interval paper: not re-checked (IUCr blocks automated access per the lead).

## Literature check for Theorem 1

One web search (2026-11-29): "number of distinct dyadic scales pairwise differences n real numbers at most 2n-3".
Nothing relevant (distinct differences / Golomb rulers, sparse rulers, rhythm distance geometry). Not searched:
MathOverflow, the "scales of a point set" / doubling-dimension literature, ultrametric embeddings. The statement
is short enough that it may be folklore; treat novelty as unknown.

## What was tried (in order)

1. Endpoint-removal induction: "removing the endpoint next to the larger extreme gap loses ≤ 2 bins". FALSE:
   (0, 1, 12, 13, 16) loses 3 bins when 16 is removed (r = 2). The weaker statement "one of the two endpoints
   loses ≤ 2 bins" held for every integer set in [0, 80] with N ≤ 5 and in [0, 40] with N = 6 (verify.py,
   section 1); not proved and not needed.
2. Abstract axioms (bin of a union of two adjacent intervals is max or max + 1): show N = 4 gives ≤ 5 by hand;
   not pursued further.
3. Minimal-interval charging (each bin charged to a gap or to a minimal interval of ≥ 2 gaps; laminarity would
   give N − 1 + N − 2): FAILS, minimal intervals can cross (0, 0.75, 1.5, 5 at r = 2: bins 0 and 2 have
   crossing minimal intervals).
4. Split at the largest gap (works; PROOF.md, Theorem 1). Key point: on each side the distances from an end point
   step by at most the largest gap g, so every bin [r^k, r^(k+1)) with g ≤ r^k ≤ that side's diameter is already
   hit inside the side (bin width ≥ r^k ≥ g when r ≥ 2). Cross lags can only add bin(g) and the bins whose lower
   edge lies above the larger diameter M and below the full diameter D ≤ 3M (≤ 2M if one side is a point).

## Threshold in r (computed, heuristic search + exact verification)

Float hill-climb on log-gaps (25 restarts × 1200 steps, N = 4..7), every reported witness re-checked in exact
rational arithmetic (verify.py section 3):
- exceeds 2N − 3: r = 3/2 (N = 4..7: 6, 8, 11, 13 bins), r = 31/20 (N = 4..7: 6, 8, 10, 12), r = 8/5 (N = 4: 6).
- nothing above 2N − 3 found: r = 13/8, 33/20, 17/10, 9/5, 19/10 (N = 4..7). Not exhaustive.
So the sharp threshold lies in (8/5, 2]; φ ≈ 1.618 is between 8/5 and 13/8, and φ is exactly where the
construction {0} ∪ {r^(2j)} stops working. Conjecture: the bound 2N − 3 holds for all r ≥ φ and fails for every
r < φ at some N. Where the proof uses r ≥ 2: density lemma and the one-point case.
An earlier rounding to integers ×10^6 gave false negatives (lost witnesses); the final witnesses are the exact
binary rationals of the float search (r = 8/5) or small integers that re-verify exactly.

## Multiplicity (r = 2, integer times, τ₀ = 1)

Exhaustive DFS over schedules inside [0, 2^K] (verify.py section 4). The window is NOT proved sufficient for
m ≥ 2. (Proved fact: any gap ≥ 2^K can be shrunk to 2^K without changing any pair with lag < 2^K, so the window
[0, (N − 1)·2^K] is sufficient; it was too large to search in this run.)
- m = 2: N = 3, 4, 5, 6 → K = 1, 3, 5, 7 (2N − 5 for N ≥ 4), example schedules [0,1,2], [0,1,2,5],
  [0,1,2,5,17], [0,1,2,5,17,65] = {0, 1, 2} ∪ {4^j + 1}. Fibonacci (first N terms 0,1,2,3,5,8,…) gets 1, 2, 3, 3
  octaves with m = 2.
- These m = 2 values meet the counting bound ⌊N(N − 1)/4⌋, so they are exact despite the window.
- m = 3 (exhaustive over ALL schedules, using the proved reduction to gaps ≤ 2^K; deficit pruning): N = 3..7 →
  K = 0, 2, 3, 5, 7 (counting bound ⌊N(N − 1)/6⌋ reached for N ≥ 4); witnesses [0,1,2,3], [0,1,2,3,6],
  [0,1,2,3,8,18], [0,1,2,3,8,18,66]. Fibonacci: 0, 2, 2, 3, 4.
- A first version of the m = 3 search used the window [0, 2^K] and returned 0 for every N (the window is too small
  at small K, and the K loop stopped at the first failure); fixed by the proved gap reduction.
- m = 2 at N = 7 (window [0, 2^K]) did not finish in about 2 minutes; dropped. A second attempt, exhaustive with
  the proved gap reduction (gaps ≤ 1024) and deficit pruning, for "≥ 2 pairs in each octave 0..9 with 7 frames",
  timed out after 200 s (pure Python; script .scratch/xpcs-log-lag-schedules/f2n7.py, not kept). So
  f_2(7, 2) ∈ {9, 10} is undecided (9 from Theorem 5, 10 from counting).
Trivial upper bounds: f_m ≤ 2N − 3 and f_m ≤ N(N − 1)/(2m).

## What a next run should do first

1. Formalize Theorem 1 in Lean for natural-number times and r = 2 (split at the largest gap; the density lemma is
   a Nat.find argument; the counting is about powers of 2 in (M, 3M]). Then f_1(N, 2) = 2N − 3 is fully in Lean.
2. Settle φ ≤ r < 2: the density lemma fails there, so a new argument is needed; first run an exact (LP over bin
   assignments) search at r = φ for N ≤ 7 on real times.
3. m ≥ 2: decide whether f_2(N, 2) is 2N − 5, 2N − 4 or 2N − 3 for N ≥ 7 (the Theorem 5 family gives 2N − 5;
   a 3000-sample random search at N = 7, 8 found only 5 and 7, worse than the family), find an m = 3 family
   (no pattern identified from the optima [0,1,2,3,6], [0,1,2,3,8,18], [0,1,2,3,8,18,66]), and compare
   with Fibonacci in golden-ratio bins inside the proved window.

## Log

- 19:08 start; 19:10 files created; 19:11 endpoint lemma refuted; 19:13 proof found (split at largest gap);
  19:15 Check.lean passes; 19:16 r < 2 witnesses verified; 19:17 m = 2 values to N = 6; 19:20 m = 3 exact to N = 7; 19:22 Check.lean gains
  density lemma and multiplicity witnesses; 19:23 m = 2 family 2N − 5 for all N (paper) and to N = 20 (computed);
  19:27 f_2(7, 2) search timed out; wrap-up.
