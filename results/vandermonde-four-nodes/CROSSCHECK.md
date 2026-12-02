# Referee report: four-node Vandermonde conditioning (computer-assisted proof)

Referee: claude-opus-5-5 (review sub-agent, run "referee-r4"), 2026-11-29.
Status: complete. Verdict in §6.
Scripts: `.scratch/referee-r4/v_*.py`.

## 1. Statement against the source

The lead (PCL-04) and NOTES.md record Gautschi's question: for ordered real nodes x₁ < … < x₄, V_ij = x_j^{i−1}
(rows = powers 0..3, columns = nodes), K(x) = ‖V‖_∞‖V⁻¹‖_∞ with the maximum absolute row sum; is the
minimiser unique (scale free, no interval)? The coordinator read Gautschi 1990 §III (conjecture of uniqueness
for every n, with symmetry) on 2026-11-28; I did not re-fetch it. I checked that the proof uses exactly this
objective:

- Orientation: with columns = nodes, (V⁻¹V)_{jl} = Σ_i (V⁻¹)_{ji} x_l^i = δ_{jl}, so row j of V⁻¹ is the
  ascending coefficient vector of the Lagrange cardinal polynomial at x_j, and ‖V⁻¹‖_∞ is the maximum over
  nodes of the sum of absolute cardinal coefficients. This is the quantity in PROOF §1 and in Lean
  (`V x := (Matrix.vandermonde x).transpose`; mathlib's `vandermonde` has entries v_i^j, so the transpose
  has rows = powers). NOTES.md records that Gautschi's 1990 §II (2.4)–(2.7) uses the same
  cardinal-coefficient expression, and the symmetric optimum computed here (11.77553…) agrees with
  Gautschi's published symmetric four-node value (NOTES.md, coordinator); with the other orientation the
  numbers would differ, so this is a consistency check that the objective is the source's.
- The forward norm is max over powers of Σ_j |x_j|^i; PROOF §1's max(n, Σ|x|^{n−1}) is right (weighted
  AM–GM, re-derived), and Lean proves it at S = 4 (`normalized_forward_norm`).
- Symmetries: reflection x ↦ −x (with reversal) preserves K (row sign flips and a column permutation of V;
  column sign flips and a row permutation of V⁻¹). Dilation is handled by §1. The minimiser being
  reflection-symmetric and unique is the statement proved.

**No mismatch found.**

## 2. The paper argument (PROOF.md §§1–3, §5), line by line

- §1 row formula: R_i = (1 + |e₁| + |e₂| + |e₃|)/|∏(x_i − x_j)| with e's of the other three nodes. Re-derived.
  Lean: `inverse_formula`, `inverse_norm` (kernel-checked).
- §1 scale reduction: under x ↦ sx the degree-j inverse coefficient scales by s^{−j}; for s³S ≤ 4 the
  condition is 4·max_i Σ_j s^{−j}|c_ij|, strictly decreasing (leading coefficient ≠ 0); for s³S ≥ 4 it is
  S·max_i Σ_j s^{3−j}|c_ij|, strictly increasing because no cardinal numerator is a pure power (the other
  three nodes are distinct, so not all zero). Max of strictly monotone functions is strictly monotone. So
  every shape has a unique optimal scale, at Σ|x|³ = 4, where K = 4·max R_i and |x_i| ≤ 4^{1/3} < 2. Correct
  (paper only; not in Lean).
- Reflection: x ↦ −x with reversal multiplies rows of V by ±1 and permutes columns, and does the transpose
  operations on V⁻¹, so both row-sum norms are unchanged. Correct (paper only).
- §2 symmetric benchmark: inner/outer row numerators (1+a)(1+B²), (1+B)(1+a²) and denominators
  2a(B²−a²), 2B(B²−a²) re-derived; the inner row dominates; F = N/D; F′ ∝ H on a³ + B³ = 2 (checked by
  `verify.py` symbolically and by Lean `tangent_stationarity`). The uniqueness of the symmetric minimiser is
  kernel-checked (`symmetric_max_iff`, via `polyA` strictly increasing on [0,1] and `stationary_unique`), so it
  does not depend on sympy's root counting.
- §3 comparison: re-derived every step. |z+d|³ + |z−d|³ ≥ 2d³ + 6dz² (equality for |z| ≤ d; for |z| > d the
  difference is 2(|z|−d)³); B³ − b³ ≥ 3(bm² + ak²); (B−b)(B+2b) ≥ 0 step; the two signed numerator bounds
  (+,+,−,−) and (+,−,−,+); J = C(1 + b² − m²) − 2mk; the mean denominator 2aT; the mediant inequality
  max(n₁/d₁, n₂/d₂) ≥ (n₁+n₂)/(d₁+d₂); the identity J − rT = L(B² − b²) + Lm² − 2(1+r)mk + rk² (I expanded
  it: the difference is C(1+B²) − r(B²−a²) = 0); positive definiteness iff A₀ > 0 and A₀E₀ > (1+r)². At
  m = k = 0, normalisation forces b = B. Correct, and also kernel-checked (`middle_rows`, `deficit`,
  `midpoint_strict`, `asymmetric_comparison`).
- §5 orders two and three: re-derived (order 3: numerator − 5d/3 ≥ 2|m| − m²/3 + k²/3 + 5(k−m)²/3 after
  substituting 2b² = 3 − 2m² − k²). Correct.

## 3. The branch-and-bound (`verify.py`), code review

Read line by line.
- **No floating point anywhere in the certificate.** Interval endpoints are Python integers in units of
  2^−30; `+`, `−` exact; `*` takes min/max of the four endpoint products with floor/ceil division by S
  (outward); `posdiv` asserts a nonnegative numerator and positive denominator and rounds outward;
  `mag()` = [max(0, lo, −hi), max(hi, −lo)] is a correct enclosure of |x|; cube roots by
  `sympy.integer_nthroot` with an asserted bracket, floor for the lower end and ceiling for the upper.
  In `algebra()` all decimal bounds are exact `Rational`s and root counts are Sturm counts.
- **Each test is sound.** "order": a ≥ b, or |k−m| ≥ b−a, throughout the box ⟹ no ordered point.
  "scale": the enclosure of Σ|x_i|³ misses 4 ⟹ no normalised point. "row": 500·num.lo > 1472·den.hi
  with num a lower bound of the exact numerator and den an upper bound of the absolute denominator ⟹
  4R_j > 1472/125 at every ordered point of the box ⟹ K > 1472/125 > K* for normalised points (K* < 11.7755336774
  is checked exactly). "comparison": a lower bound of A₀E₀ − (1+r)² over the (a,b)-projection of the box is
  > 0 ⟹ PROOF §3 applies to every normalised ordered point in the box.
- **Domain and reductions.** The initial box [0,2]³ × [−2,2] in (a, b, m, k) contains every normalised
  ordered chart with m ≥ 0 (|x_i| ≤ 4^{1/3}); reflection gives m ≥ 0; scale gives normalisation.
  Bisection keeps both closed halves, and an unresolved box that cannot be split is an assertion failure.
- **Link to Lean.** Lean's hypothesis `classified a b m k` is `comparison a b (radius a) ∨
  1472/125 < 4·‖V(chart)⁻¹‖_∞`. A "comparison" leaf gives the first disjunct (same formula; `radius a` is the
  real cube root when 2 − a³ > 0, which the Python test requires); a "row" leaf gives the second; "order" and
  "scale" leaves contain no admissible point. This correspondence is by reading, not machine-checked.
- **Trusted comparisons:** none in floating point. The only trust is in Python integer arithmetic and the
  correctness of `verify.py`'s ~60 lines of interval code, which I read and then tested (§4).

## 4. Computations

- `verify.py` re-run 2026-11-29: passes in 2.1 s, the same leaf counts as reported (scale 7,602, order 368,
  row 14,165, comparison 2,915), the three degree-13 polynomials irreducible with one real root each in the
  stated intervals.
- **Leaf audit** (`v_audit.py`): re-ran the cover with `verify.py`'s own `classify`, collected all 25,050
  leaves, and checked each leaf's claim at its 16 corners and 3 random interior points with exact rationals
  (row, order, scale) or 60-digit arithmetic (comparison): 475,950 checks, **0 violations**. The leaf volumes
  sum exactly to the volume of the initial box. The candidate (a*, B*, 0, 0) lies in exactly two leaves, both
  "comparison" (a ∈ [0.53125, 0.5625], b ∈ [1.1875, 1.25], m ∈ [0, 1/16], k ∈ [−1/16, 1/16]); the smallest
  value of A₀E₀ − (1+r)² over all comparison-leaf corners is 0.140, so there is no thin spot near the
  candidate. Since the candidate is an admissible point with K* below the cutoff, no order/scale/row test can
  close a box containing it; only the comparison can, and it does.
- **Independent second cover** (`v_cover2.py`, my code, no shared code): exact dyadic rationals, my own
  integer Newton cube root, outward rounding to 2^−64 only in division and roots, a different cutoff
  (589/50 = 11.78), a different split rule and test order. It terminates in 11 s: scale 9,315, order 459,
  row 18,301, comparison 2,039 leaves, maximum depth 37, no unresolved box. So the certificate does not
  depend on details of `verify.py`.
- **The optimum** (`v_crit.py`, 50 digits): a* = 0.55523959082296457243 (root of the stated A),
  B* = 1.2228992743774394473 with P_B(B*) ≈ 3·10⁻⁴⁹; along the symmetric curve F′(a*) ≈ −5·10⁻⁵⁶ (it is a
  critical point of the smooth symmetric restriction); F(a*) = 11.775533677279562505 with
  P_K(F(a*)) ≈ 2·10⁻³⁶; the condition number from a **direct 50-digit inversion of the 4×4 matrix** (not
  the row formula) is the same 11.775533677279562505. Off the symmetric curve the objective is nonsmooth
  (two inner rows tie): over 400 random directions d and ε ∈ {10⁻³, 10⁻⁵, 10⁻⁸}, (K(x* + εd) − K*)/ε ≥ 0.0555
  after optimal rescaling, i.e. K increases at first order in every sampled direction: a strict nonsmooth
  local minimum. A random search over 10⁷ normalised shapes found nothing below 11.7792.
- `Check.lean` compiles (`./capped.sh -m 8G lake env lean ../results/vandermonde-four-nodes/Check.lean`,
  13 s, exit 0); 16 axiom reports, all `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`,
  `native_decide`, `axiom`.

## 5. What is formal and what is not

Kernel-checked: the inverse formula and norm, the forward norm at Σ|x|³ = 4, the symmetric minimiser and
its value (with isolating intervals to 14 digits), the whole §3 comparison, and
`condition_minimum_of_classified` (for a normalised chart satisfying `classified`, the candidate has strictly
smaller condition or the chart is the candidate). Not kernel-checked: the cover (Python), the scale and
reflection reductions (paper, two short arguments I re-derived), irreducibility and degree 13 (sympy). A
full Lean proof would need the cover in Lean: either a verified interval-arithmetic tactic over the 25,050
boxes, or a reflection-based checker of a box list (rational arithmetic; `decide`-style kernel evaluation of
~25k boxes is heavy but feasible with a compact certificate), plus ~100 lines for scale and reflection.

## 6. Verdict

**Correct as written (computer-assisted). No error found.** The statement matches Gautschi's question
for n = 4 as recorded in the lead; the paper steps are right; the branch-and-bound uses exact integer
interval arithmetic with outward rounding everywhere a bound is relied on; the domain and the reductions
cover every ordered quadruple; the candidate is a critical point of the symmetric restriction and a strict
nonsmooth local minimum, and the leaves around it are comparison leaves with margin. An independent second
cover with different arithmetic and cutoff also terminates. Cosmetic: the README calls this "paper proof
(unverified)"; after this review the accurate label is "computer-assisted proof, Lean-checked core,
referee-checked cover".

## 7. What I did not check

- Gautschi's 1975/1990 papers myself (the coordinator read the 1990 conjecture; I relied on NOTES.md and the
  lead for the wording and orientation).
- The Lean proofs internally beyond reading the statements of the theorems used by
  `condition_minimum_of_classified` and compiling the file.
- PROOF §1's side remarks on when the product bound is attained (not used in the proof).
- Priority (the run's literature search).
