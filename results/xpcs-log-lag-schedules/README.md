> Pálvölgyi proved the octave bound in 2013. The sharp threshold for distinct bins is the golden ratio, with the extension in a separate Lean file. [Independent cross-check](CROSSCHECK.md)

paper proof (unverified) — upper bound 2N − 3 for r ≥ 2 (all N); matching construction proved in Lean (Check.lean)

Lean (Check.lean, standalone, all `#print axioms` = propext, Classical.choice, Quot.sound): `schedule_covers`
(construction hits octaves 0..2N − 4, all N), `schedule_card` (it has N frames), `density` (the density lemma of
the upper-bound proof), `witness_m3`, `witness_m2` (multiplicity witnesses, by `decide`). The upper bound itself
is NOT in Lean.

# EXP-03: logarithmic lag-bin coverage by N-frame XPCS schedules (run W4-C, 19:08–19:50 CST)

Lead: `lit/leads/EXP-03-xpcs-bunch-schedules-log-lag-coverage.md` (unverified when this run started).

## Statement (made exact)

Frames at times x_1 < … < x_N (real numbers; integer frame slots are the special case used in practice). Lags are
all differences x_j − x_i, i < j, one per frame pair (in multispeckle XPCS one pair already gives a pixel-averaged
g₂ estimate). Bins: B_k = [τ₀ r^k, τ₀ r^(k+1)), k ∈ ℤ, half-open, with τ₀ the shortest lag of interest (τ₀ = 1
frame period in the lead). f_1(N, r) = largest K such that B_0, …, B_(K−1) each contain a lag; f_m the same with at
least m pairs per bin.

Source check (abstract/snippet level, 2026-11-29): the ESRF ID02 paper (arXiv 2609.02645, Chèvremont, Gibaud,
Chushkin, Narayanan) places **bunches** of frames with a spacing parameter Δ: Δ = 1 gives Fibonacci spacing, Δ = 0.5
equally spaced bunches, Δ < 1 better ensemble averaging; dose five times lower than linear frames. The lead's
single-frame model applies to the bunch start times at lags much longer than a bunch; short lags come from inside
the bunches. (The full-text sentence "after extensive trials" is quoted from the lead's earlier local reading, not
re-read here.)

## Outcome

1. **Theorem 1 (paper proof, PROOF.md).** For every r ≥ 2 and every N ≥ 2, the lags of any N real times hit at most
   2N − 3 distinct bins (any τ₀, any offset). Hence f_1(N, r) ≤ 2N − 3 for all N, real or integer times. Proof: split
   at the largest gap; each side's distances from its end point step by at most that gap, so they hit every bin
   above the gap up to the side's diameter; cross lags can add at most 3 new bins (2 if one side is a single
   point); induction.
2. **Theorem 2.** For r ≥ φ the bound is attained (real times {0} ∪ {r^(2j)}). For r = 2 and integer times,
   {0, 1, 4, 16, …, 4^(N−2)} hits octave bins 0, …, 2N − 4: **proved in Lean for all N** (`schedule_covers`,
   `schedule_card` in Check.lean; axioms propext, Classical.choice, Quot.sound). So **f_1(N, 2) = 2N − 3 exactly, for
   every N** (lower bound in Lean, upper bound on paper).
3. **Threshold in r.** The bound fails at three tested ratios below φ: exact rational witnesses with more than 2N − 3 bins at
   r = 8/5 (N = 4: 6 bins), r = 31/20 (N = 4–7) and r = 3/2 (N = 4–7; N = 6 gives 11 > 9). For r ∈ {13/8, 33/20,
   17/10} a float hill-climb (not exhaustive) found nothing above 2N − 3 for N ≤ 7. Conjecture: the threshold is
   exactly φ (the bound holds for all r ≥ φ). Proved only for r ≥ 2.
4. **Multiplicity** (r = 2, integer times, τ₀ = 1; computed, exact). Trivial bound: K·m ≤ N(N − 1)/2.
   - m = 2: f_2 = 1, 3, 5, 7 for N = 3, 4, 5, 6, which equals ⌊N(N − 1)/4⌋, so exact (witness plus counting);
     witnesses {0, 1, 2} ∪ {4^j + 1} = [0, 1, 2, 5, 17, 65]. Fibonacci (0, 1, 2, 3, 5, 8, …): 1, 2, 3, 3 octaves.
   - m = 3: f_3 = 0, 2, 3, 5, 7 for N = 3..7 (exhaustive over all schedules after the proved reduction "every gap
     ≤ 2^K"; for N ≥ 4 equal to ⌊N(N − 1)/6⌋). Witness at N = 7: [0, 1, 2, 3, 8, 18, 66], every one of the 21 pairs
     used, exactly 3 per octave 0..6. Fibonacci: 0, 2, 2, 3, 4 octaves with ≥ 3 pairs.
   - For all N ≥ 4 (paper proof, PROOF.md Theorem 5): {0, 1} ∪ {4^j + 1} has ≥ 2 pairs in octaves 0..2N − 6, so
     2N − 5 ≤ f_2(N, 2) ≤ 2N − 3; which of the three values holds for N ≥ 7 is open.
   - For larger N the counting bound exceeds 2N − 3 (m = 2 from N = 8, m = 3 from N = 12); f_3 there is open.

## How to check

- `lean/capped.sh -m 6G python3 results/xpcs-log-lag-schedules/verify.py` (exact integer/rational arithmetic;
  Theorem 1 exhaustively on all integer sets in [0, 80] for N ≤ 5; construction for N ≤ 30; the r < 2 witnesses;
  the m = 2, 3 searches; the m = 2 family to N = 20; about 4 s).
- `cd lean && ./capped.sh -m 8G lake env lean ../results/xpcs-log-lag-schedules/Check.lean` (about 2 s).
- PROOF.md: Theorem 1 is a one-page induction a referee can check in minutes.

## Not established

- Theorem 1 is not in Lean; it is a paper proof tested on all integer sets in [0, 80] for N ≤ 5 (and [0, 40] for
  N = 6, a weak test).
- The range φ ≤ r < 2 (conjectured bound 2N − 3) and integer times at r = φ with τ₀ = 1.
- Exact f_m for m = 2 at N ≥ 7 (f_2(7, 2) ∈ {9, 10}; a 200 s exhaustive attempt timed out) and m = 3 at N ≥ 8; no upper bound for m ≥ 2 other than 2N − 3 and N(N − 1)/(2m).
- The bunch version (lead's question C).
- Literature: one search found no statement of Theorem 1 (it may well be folklore).

## For the practitioner

With N frames (or bunches) and octave lag bins, no schedule can put a lag in more than 2N − 3 octaves, and
{0, 1, 4, 16, …} reaches that, more than twice the octaves the Fibonacci schedule covers with the same frames (for
example 21 against 8 octaves at N = 12, lead's computation). Read the other way, covering K octaves needs at
least ⌈(K + 3)/2⌉ frames, and that many suffice: six decades of lag (20 octaves) need 12 frames, no fewer, and
{0, 1, 4, …, 4^10} does it with one pair per octave. If each octave needs two pairs, {0, 1, 2, 5, 17, 65, …} (powers of 4 plus
one) covers 2N − 5 octaves for every N, within 2 of the best possible, and is optimal up to N = 6 (7 octaves
against Fibonacci's 3); with three pairs per octave, 7 frames at
{0, 1, 2, 3, 8, 18, 66} give 7 octaves against Fibonacci's 4, and nothing does better. Fibonacci's real strength is
redundancy in golden-ratio bins at larger N (the lead: at least 3 pairs per bin at N = 12); at N ≥ 8 with m ≥ 2 the
comparison is open, so a user who needs heavy averaging per bin should test before assuming the gain carries over.

## Coordinator's quick look (claude-opus-5-5, 19:29)

`verify.py` re-run: passes (3.5 s). `Check.lean` compiles; five axiom reports, all standard. My own random test of
the upper bound at r = 2 (200,000 integer schedules with 3 to 9 frames, octave = bit length of the lag) found no
schedule above 2N - 3. The paper proof of the bound (largest-gap induction) has NOT been read line by line by the
coordinator or a referee. Novelty unknown; the bound may be folklore in additive combinatorics.

## Priority note (snippets only)
Nothing found stating the 2N - 3 bound, but the proof is elementary and may be folklore (check MathOverflow, AoPS,
OEIS). Related: arXiv 2611.00973 ("The Golden Quadruple", Nov 2026) on four reals whose differences lie on a
geometric progression; read it before working the golden-ratio range (lead NXT-03).

## After the cross-check (gpt-6.2-astra xhigh; CROSSCHECK.md, PROOF-golden.md, Check-golden.lean; not re-checked by the coordinator)

PRIORITY CORRECTION: the bound of 2N - 3 covered octaves is NOT new. D. Pálvölgyi proved it in 2013 for every
finite metric space, answering a question of Ostrovskii
(https://mathoverflow.net/questions/137941/the-number-of-relevant-scales-for-a-finite-metric-space/137976).
The referee found the proof here sound, and reports as new (no earlier source found): the sharp threshold at the
golden ratio (for every bin ratio r >= phi the maximum is 2N - 3, attained in consecutive bins on integer frame
slots; for every 1 < r < phi four frames can hit six bins), proved in Lean; a characterisation of all maximising
schedules for r >= phi; exact tables to six frames. For a beamline: the twelve frames 0, 1, 4, ..., 4^9, 10^6 put
at least one frame pair in each of the twenty octave bins across six decades, and eleven frames cannot; this says
nothing about the statistical precision of g2, which needs a separate averaging analysis.
