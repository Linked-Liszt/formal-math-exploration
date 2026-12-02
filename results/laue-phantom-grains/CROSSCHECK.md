# Review of results/laue-phantom-grains

**Verdict (final, 19:22 CST): correct** on all four checked points, with one Lean nit (completeness of
the M = 20 and M = 50 lists not covered by `lines_complete`) and the already-disclosed conditional parts.

Referee: claude-opus-5-5, 2026-11-29, wave 4 (hard stop 19:50 CST). Started 19:08. Own scripts in
`.scratch/laue-phantom-grains-review/` (`ext.py`, `ext2.py`, `ext3b.py`, `fin.py`, `bigM.py`, `dom.py`, `scen.py`); none of the run's code imported.

Plan: (1) extremal limit claim; (2) F, M = 20 exception; (3) Lean statements; (4) certificate soundness.
Not repeated (coordinator did): twin recounts, compiling Check.lean.

## 1. Extremal claim in the limit (c*(2) = 5/9, c*(3) = 19/27, c*(4) = 7/9, only distinct twins)

### Paper reduction, read line by line (PROOF §§1, 2, 4)

- *Union limit (Thm 1).* `v` is explained by some member iff `H(v) ≤ M·min(1, max_R r_R(v))²` (by (0.1) for each
  member), so the limit is `E min(1, max r)³` given WO's equidistribution lemma. Irrational members explain O(M)
  lines (WO §3) and drop out. Correct, conditional on WO §2 exactly as the README says.
- *Union bound step.* `c(S) ≤ c(S∖R) + L(s_R)` holds at every M, hence in the limit. Not circular: use the candidate
  value `V_k` in place of `c*(k)`; a set with a member of `L < V_k − c*(k−1)` is strictly below `V_k`, and the
  rest is a finite search. Strictness is inherited, so "attained only by" is fine.
- *`L(s) ≤ 1/q(s)`.* Comes from WO §2 (line 31): per prime `E r_p³ = 1`, independence (CRT) and Jensen for the
  concave `x ↦ min(1, x)` give `L(s) ≤ E min(1, r_p³) = p^{-a}`. I re-derived it; correct. I also checked
  `E r³ = 1` on my own brute-force laws for index 3 and 5.
- *Lemma 2.1 (rank one mod p).* Correct (Smith form, `BBᵀ = BᵀB = s²I`).
- *Lemma 2.2 (domination).* Correct for pure prime-power index `p^a`: if `u·v ≡ 0` the index-p relative has
  `r ≥ 1`; otherwise `V_p(R′) = 0` forces `p^{2a}H ≤ M`, which is more than the `p²H ≤ M` the index-p relative
  needs. Pointwise in the residue (so it also holds for the limit integrand). Needs an index-p relative at every
  conic point: for p = 3 the twins (B_a ≡ 2aaᵀ mod 3, tangent point a); in general computed for p ≤ 13 only.
- *Step (b), index-9 members.* The one-at-a-time replacement argument is fine; I checked the multi-member case
  (two index-9 members with the same tangent point give a duplicate twin, so strictly below c*(k)). In any case my
  computation below includes the 12 index-9 classes directly and does not use (b).
- *Step (c).* The independence of prime-index p ≥ 7 members from the 3- and 5-adic variables, and the union size
  `m(p+1) − m(m−1)/2` of m distinct tangent lines (a point off a conic in odd characteristic lies on exactly two
  tangents), are correct. If two classes shared a tangent point the formula would only overestimate, so it is a
  valid upper bound regardless of the p ≤ 13 bijection.

### Own exact computation (independent code)

- Classes enumerated from primitive integer quaternions of norm s, 2s, 4s, kept if the reduced denominator is s,
  classes `R·O`: index 3, 5, 7, 9, 11, 13, 15 give 4, 6, 8, 12, 12, 14, 24 classes (agrees with the run).
- Local laws of V_p by brute force over all residues mod p^{2a} primitive at p, for every class: identical within
  each index, e.g. index 3: (9/13, 11/39, 1/39); the 3- and 5-parts of all 24 index-15 classes have the index-3 and
  index-5 laws. L(3..15) = 1/3, 1/5, 1/7, 1/9, 1/11, 1/13, 7/93.
- Reduction lists recomputed over all s with prime-power factors in {3 or 9, 5, 7, 11, 13} (the only ones
  allowed by `L ≤ 1/q(s)`): k=2 {3}; k=3 {3, 5}; k=4 {3, 5, 7, 9, 11, 13, 15}; the largest excluded value at k=4 is
  L(21) = 0.0510 < 2/27. **Agrees.**
- Exhaustive exact `c(S)` over all subsets of the 46 classes of index 3, 5, 9, 15 (3-adic data mod 81, 5-adic
  mod 25, residues grouped into 99 × 28 patterns), up to O_h conjugation: k = 1, 2, 3, 4 give 4, 53, 665, 6,923
  canonical subsets; plus every split of the remaining members over 8, 12, 14 classes of index 7, 11, 13 by the
  tangent-union formula (18, 193, 2,368 mixed configurations for k = 2, 3, 4).
  Maxima: **5/9, 19/27, 7/9, each attained only by distinct twins.** Runners-up (exact): 43/93 (T+Σ5),
  179/279 (2T+Σ5), 637/837 (3T+Σ5); with index-9 members 11/27, 59/81 (3T+Σ9); with a prime ≥ 7 member
  73/171, 317/513, 1147/1539. **Agrees with PROOF §4 in every value I compared.**

- *Sanity check of Theorem 1 for mixed unions* (`bigM.py`): direct counts on the P list at M = 900 (47,017 lines)
  against my exact limits: T+Σ5 0.4625 vs 43/93 = 0.4624; 2T+Σ5 0.6421/0.6422 vs 179/279 = 0.6416; 3T+Σ5 0.7620 vs
  637/837 = 0.7611; 4T 0.7790 vs 7/9 = 0.7778. (All six Σ5 classes give the same values with the same twins.)
- *Domination lemma, independent check* (`dom.py`): every class of index 9, 27 (resp. 25) explains a subset of what
  the twin (resp. Σ5 class) with the same tangent point explains, on F at M = 400, I at M = 300, P at M = 200
  (12 + 36 + 30 classes each, 0 violations); tangent points of the 4 twins and of the 6 Σ5 classes are distinct.

Verdict on (1): **correct** (conditional on WO §2 equidistribution and WO §3 irrational bound, as stated).

## 2. Finite cutoffs, including the F, M = 20 exception

Own all-rotations enumeration (`fin.py`, pure Python, exact integers): every rotation matching at least two lines
is fixed by an ordered pair of phantom lines (the first an O_h-orbit representative), an ordered pair of target
lines and two signs, subject to equal signed cos²; its full match set is read off from the exact signed-square
invariants (two dot products and one determinant), so irrational rotations are included; match sets are closed under
O_h, sets equal to the whole list (R ∈ O) dropped, singletons allowed to add one line; exact branch and bound over
maximal sets. Rational classes of index ≤ 15 are enumerated separately to identify maximizers.

| list, M | lines | k = 1..4 (mine) | PROOF §6 |
|---|---:|---|---|
| F, 20 | 49 | 16, 27, 33, **38** | 16, 27, 33, 38 |
| F, 10 | 13 | 5, 8, 11, 13 | 5, 8, 11, 13 |
| F, 30 | 73 | 25, 41, 52, 58 | 25, 41, 52, 58 |
| I, 10 | 33 | 7, 13, 19, 24 | 7, 13, 19, 24 |
| I, 20 | 85 | 31, 50, 63, 70 | 31, 50, 63, 70 |
| P, 10 | 61 | 19, 32, 42, 49 | 19, 32, 42, 49 |

F, M = 20 in detail: each twin explains 16 lines, the four twins together 34; each Σ5 class 11, each Σ7 class 7,
each Σ9 class 5; three twins + a Σ5 explain **38**, two twins + two Σ5 also 38, and nothing (over all rotations)
explains more than 38 with four grains. **The exception is confirmed exactly**, and so are both stated maximizer
types. The P, M = 20 row (157 lines) and the seed rows (M ≥ 30 for P and I, M ≥ 50 for F) were not re-run.

## 3. Lean statements in Check.lean, in plain words

- `twin_explained`: for a primitive integer `v` whose line carries an allowed vector of squared norm ≤ M (v on the
  list), the line through `2a(a·v) − 3v` (three times the half turn about the diagonal a, a ∈ {±1}³) carries an
  allowed vector of squared norm ≤ M iff `3 | a·v` or v's line carries an allowed vector z with `9|z|² ≤ M`.
  Since the half turn is its own inverse this is exactly "the twin variant explains v" in the README sense, and
  `shortBy_iff` identifies the last condition with `9H(v) ≤ M`. **Matches the README.** `union_explained`: the
  same for a nonempty list of diagonals (the nonemptiness is needed for the `9H ≤ M` direction). Matches.
- `Primitive` (∃u, u·v = 1) is gcd 1; `Allowed` is the P/I/F reflection condition; `ShortBy` quantifies over all
  allowed multiples, so it is the first-allowed-harmonic condition. Definitions are faithful.
- `planes_card`, `off_planes`: the unions of the first 1..4 planes a^⊥ in F₃³ have 9, 15, 19, 21 elements; the
  nonzero residues off all four are ±eᵢ. Match.
- `counts_*`: kernel evaluation of `countRow k M r` = [length of `lines k M r`, number passing `twinTest` for the
  first 1..4 diagonals]. `lines_spec` (listed ⇒ primitive and on the list) and `test_iff` (test ⇔ explained by a
  listed twin) are correct. **Nit:** `lines_complete` requires `M ≤ r²`, but the count theorems use r = 4 at M = 20
  and r = 7 at M = 50 (16 < 20, 49 < 50). So for the M = 20 and M = 50 rows Lean does not certify that the list
  is complete; it is true (an entry of a vector with |v|² ≤ M is at most ⌊√M⌋ = 4 resp. 7), the coordinator's
  recount agrees, and changing the hypothesis to `M < (r+1)²` would close it. Only the M = 100 rows are fully
  connected to the mathematical count inside Lean.
- Nothing asymptotic or extremal is in Lean, as the README says.

## 4. Per-pattern certificate soundness

- `spotScore R c H Y` = number of observed y with some predicted h and `|Rh ∓ y| ≤ c`. `cell_bound`: if every
  `R₀h` is within d of `Rh`, score at tolerance c of R ≤ score at d + c of R₀ (triangle inequality). Correct.
- `certificate_sound`/`outside_of_score`: if cells cover a set X (hypothesis `cover`, in matrix form) and each
  cell's inflated centre score is ≤ s₂, then every R in X scores ≤ s₂, and any R scoring > s₂ is not in X.
  Correct and exactly the logical core needed.
- `rodrigues_box`: for pure quaternions p, p₀ with ‖p − p₀‖ ≤ d, the rotations by (1+p)/‖1+p‖, (1+p₀)/‖1+p₀‖
  move any x apart by ≤ 2d‖x‖. Correct statement of the box lemma in quaternion form.
- Against the code (`verify.py` `search`, read): initial 8³ boxes tile [−5/12, 5/12]³ exactly, children tile
  parents; inflated chord `c + 2√3·h` equals `c + 2d` with `d = √3 h` (the box diagonal half-length) ✓; boxes
  with inflated count < τ are discarded, so s₂ = τ − 1 ✓; the match test `|cos| ≥ 1 − C²/2 − 10⁻⁹` is the chord
  test for unit vectors, loosened ✓; `regions` assigns every kept leaf to some region ✓.
- So the Lean statement **does imply** the claim "every orientation explaining ≥ τ spots lies in a listed region",
  provided the `cover` hypothesis, which Lean does not supply: it needs (i) that the matrix built by
  `quat_to_mat` is the matrix of x ↦ q x q⋆ (standard, not formalized; README says so), (ii) the cube contains a
  representative of every orientation class mod O (√2 − 1 < 5/12, quoted from AE) and score invariance under O
  (H is O-invariant; not stated in Lean), (iii) floating point: a 10⁻⁹ margin, not interval arithmetic. The
  region "lower bound" is a float score at a sampled centre with the same permissive margin, so strictly it is a
  lower bound only up to that margin; the uniqueness certificate inherits this. All of this is disclosed in the
  README's "What is NOT established" list; I found nothing undisclosed.

## 5. Other observations

- README item 7 / PROOF §6 says "exhaustive over all rotations, rational or not" for every row; for the seed rows
  (P and I at M ≥ 30, F at M ≥ 50) this rests on WO §5's seed and plane arguments (reviewed there) and is not
  re-checked here. The "all rotations" rows I re-ran agree (§2 above).
- Prop. 4.1 (no finite set explains everything; `sup_k c*(k) = 1`) re-read: the interior-point count
  p(p−1)/2, the bound `r_R ≤ 1/s_R ≤ 1/3` when every V_p = 0, and `(p+1)/(p²+p+1) > 1/(p+1)` with divergence of
  Σ1/p are all correct.
- The README's "practical consequences" and the T2 tables (sampled frequencies, synthetic patterns) and T3
  (Prop. 10.1) were not checked, except that I read the T3 proof once and found no error.
- Wording: README item 5 says "Twin-type phantoms above 1/3 come from two present grains that are distinct twins
  of the phantom". As a statement about *all* phantoms it is only supported by the searches (phantoms of index
  ≤ 13 for the two present sets in PROOF §5); the theorem behind it is Lemma 2.2 (3-power relatives sharing one
  tangent point add nothing). The README does label it "the search found", so this is a reading note, not an error.
- That search, re-run independently (`scen.py`, exact limits from brute-force local laws): parent + T1 present,
  all 43 phantoms of index 3, 5, 7, 11, 13 relative to the parent (other than present ones): maximum **1/3** (the
  three sibling twins; relatives of index 3 and 9), next 19/93. Parent + T1..T4 present, all 40 phantoms of index
  5, 7, 11, 13: maximum 101/465 ≈ 0.217. **Agrees** with PROOF §5 for these indices; index-9 phantoms not
  re-run.

## Verdict

**correct** for the four points asked, with one nit:

1. Extremal limit claim: paper reduction read line by line (union bound, `L(s) ≤ 1/q(s)` via Jensen, rank-one
   lemma, domination, index-9 replacement, independence of primes ≥ 7) and found sound; independent exact
   exhaustive computation (own class enumeration, brute-force local laws, 46 classes of index 3, 5, 9, 15 plus
   index 7, 11, 13) reproduces 5/9, 19/27, 7/9 with distinct twins as the only maximizers, and every runner-up value.
   Conditional, as the README says, on WO §2 (equidistribution) and WO §3 (irrational rotations explain O(M) lines).
2. F, M = 20: 38 of 49 for three twins + Σ5 (and for two twins + two Σ5), maximum over all rotations, four twins
   34; recomputed exactly by an independent all-rotations enumeration; five other small-cutoff rows also agree.
3. Lean statements say what the README says. Nit: `lines_complete` needs `M ≤ r²`, which fails for the M = 20
   (r = 4) and M = 50 (r = 7) count theorems, so list completeness for those rows is outside Lean (true, and
   fixable by weakening the hypothesis to `M < (r+1)²`).
4. `certificate_sound` / `outside_of_score` imply the branch-and-bound claim once the `cover` hypothesis is
   supplied; supplying it needs the quaternion-to-matrix identity, the cube ⊇ fundamental zone fact and O-invariance
   of the score (none in Lean), and the code is floating point with a 10⁻⁹ margin. All disclosed in the README.

Not checked: seed-method finite rows, detector statistics, T2 experiments, T3, literature/priority, WO's lemmas.
