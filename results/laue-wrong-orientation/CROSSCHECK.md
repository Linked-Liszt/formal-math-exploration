VERDICT: NO ERROR FOUND in the mathematics of PROOF.md §§1–6 or in the README table (all 300 list/cutoff cells reproduced independently).
PRESENTATION/SCOPE ISSUES FOUND in the README: the "indexing rule" holds only if every counted spot is known to have true index h·h ≤ 100 (with true index up to 150 a twin candidate already reaches 601 > 577), and "sharp limiting fraction" means sup of pointwise limits, not a uniform statement.
Minor gaps only (sketched but standard steps); none affects a stated result. Referee: adversarial review, 2026-11-26.

# Referee report: `PROOF.md` and `README.md` (laue-wrong-orientation)

I wrote my own code in `.scratch/laue-review/` before reading `verify.py` or `checks/LAU_wrong_orientation_recheck.py`. I read both only at the end, to compare with the text (see "Code versus text"). Each step of the proof was first checked by hand, then tested numerically wherever a test could catch an error.

Labels used below: **[false]** means the statement is false. **[gap]** means the statement is probably true but the proof is incomplete. **[presentation]** means the content is right and the wording or framing is the problem. **[ok]** means checked with nothing found.

## §1 Length cutoff and coincidence lattice — [ok]

- **s is odd and B = sR has content 1.** A common divisor d of the entries gives d² | s² from a row norm, so (s/d)R is integral and minimality forces d = 1. If s were even, each column would have squared norm ≡ 0 mod 4, so all its entries would be even, contradicting content 1. Correct.
- **Smith invariants (1, s, s²).** adj(B) = det(B)B⁻¹ = s³·(sR)⁻¹ = s²Rᵀ = sBᵀ, so the gcd of the 2×2 minors is s·content(B) = s, and det B = s³. Correct.
- **Index of the coincidence lattice.** The set {h : Rh ∈ Z³} = {h : Bh ≡ 0 mod s} has index s, which follows from the Smith form. Correct.
- **Numerical check of the above.** For all 21 cubic classes with s ∈ {3,5,7,9,15,21,25,27,35,45} I checked the content, the gcd of 2×2 minors, the determinant, and the residue count of {h mod s : Bh ≡ 0 mod s} (`highindex.py`).
- **g divides s², and the image length is s|h|/g.** BᵀBh = s²h with gcd(h) = 1 gives g | s². The primitive image is Bh/g, of length s|h|/g. The match condition is n(h) ≤ M·min(1, g/s)², and g is a function of h mod s². Correct.

## §2 The rational limit — [ok], with one minor [gap]

- **Tails.** I re-derived T(t) from the Smith form, covering both ranges t ≤ a and a < t ≤ 2a; the factor (1−p⁻³) normalises by primitivity. To test this without the Smith-form reduction, I enumerated h mod p^{2a} (primitive at p) using the *actual* matrices B. The enumeration covered all 22 cubic classes for s ∈ {3,5,7,9,15,21,25,27,35,45,105}, including 3³ (modulus 729) and 5² (modulus 625). The resulting law of v_p(gcd(Bh)) equals the displayed tails exactly, as Fractions (`lsc.py enum`).
- **Consequences.** By hand, μ(1/r) = r³μ(r) for every pairing (0↔2a, t↔2a−t, and a self-paired). This gives E r³ = 1 and E min(1, r³) = T(a) + T(a+1) = p^{−a}.
  - The product inequality min(1, XY) ≥ min(1,X)·min(1,Y) is correct. Strictness on the positive-probability event "one factor > 1, another < 1, the rest = 1" is correct.
  - L(s) ≤ p^{−a} follows from Jensen applied to y ↦ min(1, cy), using independence. Correct.
  - L(15) = 7/93 and L(21) = 61/1197 hold, both by hand and exactly in code.
  - For every odd s < 400 I checked in code: L(s) ≤ p^{−a} for each p^a ‖ s; L(s) = 1/s exactly when s is a prime power; L(s) > 1/s otherwise. The largest values are 1/3, 1/5, 1/7, 1/9, 1/11, 1/13. So the supremum is 1/3, attained only at s = 3, and the next value is 1/5. Correct.
- **Does the limit depend only on s?** By the argument, yes: the law of g depends only on the Smith form, and V permutes primitive residues. Direct counts of f_M at M = 2500, 10⁴, 4·10⁴ and 1.6·10⁵ over all primitive vectors, for every class (`lsc.py direct`), agree with L(s) to within 4·10⁻⁴ relative at M = 1.6·10⁵. This includes the inequivalent pairs or triples at s = 21, 25, 27, 35, 45 and six classes at s = 105. Examples:

  | s | f_M at M = 1.6·10⁵ | L(s) | 1/s |
  |---|---|---|---|
  | 15 | 0.07526 | 7/93 = 0.07527 | 0.0667 |
  | 21a | 0.05096 | 0.05096 | — |
  | 21b | 0.05096 | 0.05096 | — |
  | 105 | 0.01287 (all six classes) | 0.012874 | 0.00952 |

  The closed formula is confirmed and 1/s is clearly refuted for mixed s.
- **[gap, minor]** The equidistribution paragraph is a sketch: finite sieve by CRT and cube tiling, plus a uniform tail. It is the standard argument and the bound (2⌊r/j⌋+1)³ ≤ 27r³/j³ for j ≤ r makes the tail claim correct. A written proof would still need the K → ∞ interchange spelled out. The numerics above make an error here very unlikely.
- **Twins, s = 3.** By hand: the column types are (±3,0,0) and (1,2,2); the second column must have its 1 in a different position, which leaves 24·4 = 96 matrices; the four half-turn cosets are distinct because T_vT_w has entries ±4/9 + (denominator dividing 3). In code (`misc.py`), I enumerated every integer B with orthogonal columns of squared norm 9 and det 27:
  - exactly 96 have content 1, so denominator 3;
  - they equal the double coset of the half turn about (1,1,1), and equal the union of the four distinct half-turn cosets;
  - the 60° twin about (1,1,1) has the same score as the half turn for every list and every M ≤ 100 (`test1_sizes_twins.py`).
- **Σ5 and Σ7 are single double cosets.** Confirmed the same way: 144 and 192 matrices, each equal to its double coset (`misc.py`). Also confirmed by quaternion enumeration of all N ∈ {s, 2s, 4s}.

## §3 Irrational rotations — [ok]

- **Frame argument.** The images of four lines with no three coplanar again have no three coplanar, so both expansions have nonzero rational coefficients. Hence the image multipliers have rational ratios, R = cQ, and c², c³ ∈ Q give c ∈ Q. Correct.
- **"Frame-free ⇒ plane plus at most one line".** Correct as written: take a triangle; every other point lies on a side; interior points on two different sides give a frame.
- **Projection bound.** |A_M(R)| ≤ 1 + ((2⌊√M⌋+1)² − 1)/2. Correct.
- **Attack.** I took every irrational rotation with at least 2 matches, found exhaustively, on P5, P10, P14, I6, I12, I20, F4, F11 and F24: about 4.4·10⁵ rotations in total (`sec3.py`).
  - Every matched set lies in a plane plus at most one line (max of |A| − max coplanar = 1).
  - Every score is ≤ Z+1 and ≤ the projection bound.
  - No violation was found.
  - Z+1 is attained (P10: J1 scores 13 = Z+1).

## §4 Centred lists — [ok]

- **Parity argument.** BᵀB ≡ I mod 2 forces every column to have weight 1 mod 2, so B mod 2 is a permutation. g is odd, so the parity class and w are preserved. Correct.
- **Independence of the odd-prime variables from parity.** Follows from CRT. Correct.
- **Implicit test.** My scorers compute the image's w directly instead of assuming it is preserved. They agree with the table everywhere.
- **Direct I and F counts** (`lsc.py directIF`) for s = 3, 5, 15 and both s = 21 classes converge to L(s): rel. error ≤ 2·10⁻⁴ at M = 1.6·10⁵.

## §5 Finite certificate and the table — [ok]

- **Logic, checked by hand.**
  - B₀ pigeonhole: rational matches have nm square, so more than B₀ matches put two of them in one (n,m) cell, and those two give a same-shell pair of pairs.
  - Irrational scores are ≤ Z+1 (§3).
  - Source and target reductions by O are independent (R ↦ g₂Rg₁⁻¹ preserves the score). Sign choices include both relative signs at right angles.
  - Inversion preserves score and s, so restricting to m ≥ n loses nothing.
  - Formula (1) is right: the inverse of [h v u] has rows eᵀ, fᵀ, uᵀ over |u|², and Ru = Rh × Rv.
  - The sorted-|q| key is score-invariant. Unit multiplication, conjugation by O (all proper signed permutations of the imaginary part), inversion and overall sign together generate the full hyperoctahedral group on q. Different keys may share a double coset (Σ5 appears as (0,0,1,2), (1,1,2,2), (0,0,1,3), (1,1,3,3)); that redundancy is harmless.
  - The Gram-signature fallback is exact and injective.
- **The specific cases the brief asked about.**
  - *Exactly two matches* (F4–F7, J6 scores 2): found.
  - *Half turns*: found by the brute force; no axis extraction is needed there.
  - *Perpendicular matched pairs*: all four sign patterns enumerated.
  - *Inversion*: no candidates lost.
  - *Twin separation*: I classify by exact s, and every s = 3 rotation is a twin (above).
- **Brute force, all M in a range.** `brute.py` and `brute_all.py` enumerate every rotation with at least 2 matches. Every ordered source pair has its first line reduced by O; every target pair is taken with equal |cos|, unreduced; all signs are enumerated. Rotations are built in floats and scored by a cross-product test.
  - The gap between matched and unmatched lines was monitored in two phases:
    - Runs for PIF ≤ 12, P ≤ 18 and I ≤ 23 used the test 1−cos < 10⁻⁹. Every unmatched line had 1−cos ≥ 1.8·10⁻⁸, i.e. an angle ≥ 1.9·10⁻⁴. At P19 this margin fell to 3.7·10⁻⁹, so the test was replaced.
    - Later runs used sin < 10⁻¹⁰. Matched lines had sin ≤ 3.2·10⁻¹⁵ and unmatched lines had sin ≥ 5.3·10⁻⁵.
  - Rational candidates were re-scored exactly with integer arithmetic.
  - Irrational maximisers were identified by a numeric O×O-plus-inverse canonical key and compared with the README's J1–J6.
  - Coverage: **P M = 1–26, I M = 1–23, F M = 1–24**. Every cell agrees with the table: size, twin, best other, and the full set of attaining types (rational s and J labels). This includes P2, 5, 10, 14, I4, 12, F4 and F11, as requested.
- **Independent shell search** (`shell.py`; same pigeonhole idea, my own implementation and exact integer formula). It found 29 810 pair-of-pairs and 6 965 classes up to inversion, scored for all three lists and all M ≤ 100.
  - B₀ and Z per list and M: at P100, B₀ = 109 and Z = 96.
  - The condition U* > max(B₀, Z+1) holds for P at M ≥ 14 (and at 9, 11, 12), for I at M ≥ 14, and for F at M ≥ 20. Every remaining row is inside the brute-force range.
  - All 300 cells agree with the table, including the attaining types.
  - Where both methods apply (P14–26, I14–23, F20–24), they agree.
- **P, M = 100.** 1729 lines, twin 577, best other 345, attained only by Σ5. Confirmed by direct count (`test1_sizes_twins.py`) and by the shell search. As a non-exhaustive cross-check, all 126 341 rational non-twin rotations with quaternion norm ≤ 3000 (`quatscan.py`) give a maximum of 345 (Σ5) for P, 181 for I and 89 for F, with Σ7 next at 253, 133 and 61.
- **README side claims.**
  - "twins win in P for M = 5…100, the 45° rotation wins for M = 2…4": consistent with the table.
  - "J1 ≅ 45° about [001]": confirmed by canonical key.
  - Each J row's h·v and k·l cosines agree, so the rotations are well defined.
- **Aside, not an error.** Some inequivalent double cosets have identical scores at every M I tried (e.g. Σ45 (1,2,2,6) and (2,3,4,4); three pairs at Σ105). The probable cause is an extra symmetry the README does not use: conjugation by improper cubic elements, which preserves every list. The "types" column is therefore finer than score-equivalence. NOTES.md already says equal counts do not imply equivalence.

## §6 Denominator bound and tolerance — [ok]

- **s ≤ M³.** b² | |k|², from a²|k|² = b²|h|² and gcd(a,b) = 1, so b ≤ √M; likewise d ≤ √M; |u|² ≤ M². The integers t with tR integral form sZ, so s | bd|u|² ≤ M³. Correct.
- **Quaternion bound.** v₂(N) ≤ 2 (count the odd coordinates; N ≡ 4 mod 8 when all four are odd). N + tr = 4q₀² and N + M₁₁ − M₂₂ − M₃₃ = 4q₁², etc., so the content of the matrix shares no odd prime with N. Hence N ∈ {s, 2s, 4s} and N ≤ 4M³. Checked on 20 000 random primitive q: no violation.
- **Tolerance ε < 1/(4M⁴).** Every constant is right, not merely plausible:
  - Dot-product drift is ≤ 2ε (chord ≤ arc).
  - Distinct squared cosines differ by ≥ 1/M⁴, so distinct |cos| differ by ≥ 1/(2M⁴). A sign flip costs ≥ 2/M. Hence exact Gram equality needs exactly 2ε < 1/(2M⁴).
  - Determinant: |det| ≥ M^{−3/2}, and the drift 3ε is below 2M^{−3/2}.
  - Frame errors are ε, 2Mε and (1+2M)ε. Summing them gives (2+4M)ε, which bounds the Frobenius norm, loosely.
  - ‖Q − I‖_F = 2√2·sin(θ/2), and θ ≤ π·sin(θ/2) by Jordan's inequality.
  - Randomised test (`tol.py`): 3500 perturbed rotations near I, Σ5, the twin and J1 at M = 3 and 10. Gram data were exactly equal (Fractions) in every case, S mapped all matched lines, and the bound held. The worst ratio ‖R−S‖_F / ((2+4M)ε) was 0.10, so the constant is conservative.
- **Last paragraph** (Σ5 and Σ7 single double cosets; the 60° twin): confirmed above.

## README "indexing rule" — numbers right, scope under-stated

- **[ok]** At M = 100, max(T, U) = 577, so ≥ 578 matches certify O and ≥ 346 certify O or a twin. The subset remark is correct: matches against a subset S of the true D_M are at most |R D_M ∩ D_M| = score(R).
- **[presentation, important for users]** The guarantee needs every counted spot to lie in the *true* list D_100. The README says this ("true lines", "in the ideal list"), but the hypothesis is two sentences away from the rule and an experimenter cannot check it without the true orientation.
  - A rational wrong orientation maps each of its predicted lines onto some true lattice line, usually of higher index.
  - If spots of true index up to h·h ≤ 150 are present and counted, the twin candidate matches **601** of its 1729 predicted lines, above the 578 cutoff. At true index ≤ 900 it matches all 1729. Σ5 goes from 345 to 363 (true index ≤ 150) and 639 (≤ 900); see `highindex.py`.
  - The rule should state the hypothesis "all counted spots have true h·h ≤ 100", or be restated as a bound on |R_c D_100 ∩ R_t D_100|.
- **[presentation]** "At cutoff 20 the corresponding strict cutoffs are 55 and 29". These numbers are the maximum wrong counts, which must be *exceeded* (≥ 56, ≥ 30). The M = 100 sentence instead gives the passing counts (578, 346). Mixing the two conventions invites an off-by-one misuse.
- **[presentation]** "The sharp limiting wrong-orientation fraction is 1/3" (Outcome) and "the sharp limiting bound is 1/5". PROOF §3 correctly says *supremum of the pointwise limits*, i.e. sup over R of lim_M f_M(R). The uniform statement, lim_M of max over R ∉ O ∪ twins of f_M(R), is neither proved nor claimed in PROOF. I believe it is plausible but did not check it. Rational rotations with s growing with M are not controlled by §2. The README should say "pointwise".

## Code versus text (read after my own checks)

- `verify.py` implements exactly the algorithm in §5: shell seeds with independent canonical first lines; acute or right-angle signs; m ≥ n; quaternion key from trace and skew, or from the R+I axis for a half turn; histograms over all M; B₀ (`shell_bound`); Z (`plane_max`); and the signed-Gram fallback `all_pairs` when max(Z+1, B₀) ≥ other. It runs in 12 s and passes under `capped.sh -m 4G`.
- Its local-law check uses the Smith diagonal directly, not real matrices, and its M = 800 table uses only odd quaternion norms N = s. My checks cover real matrices and all N ∈ {s, 2s, 4s}.
- The coordinator's `checks/LAU_wrong_orientation_recheck.py` samples about 21 cells. My recomputation covers all 300.

## What I did NOT check

- The equidistribution lemma as a formal proof (§2). It was read as a sketch and supported numerically only.
- Uniform-in-R asymptotics (see above). Any M > 100. Noncubic metrics.
- My shell search uses the same pigeonhole idea as the authors, so it is an independent implementation but not an independent argument. The argument was checked by hand, and the shell results agree with the brute force where both apply.
- The brute force builds rotations in floating point. Exactness rests on the monitored float gaps described in §5, on exact re-scoring of rational candidates, and on a numeric canonical key, rounded to 7 decimals, for naming irrational classes.
- The tolerance theorem was checked analytically and by random sampling only.
- NOTES.md: the literature screen and the M = 800 table, beyond seeing that `verify.py` reproduces it. No Lean.

## Commands run

All from the repository root, one at a time. Scripts and logs are in `.scratch/laue-review/`. The scratch venv holds numpy 2.4.1, installed offline from the uv cache.

```sh
uv venv --python python3.14 .scratch/laue-review/venv && VIRTUAL_ENV=.scratch/laue-review/venv uv pip install --offline numpy==2.4.1
PY=.scratch/laue-review/venv/bin/python
lean/capped.sh -m 4G $PY .scratch/laue-review/test1_sizes_twins.py        # sizes, twin, Sigma5/7 vs table, all 300 cells
lean/capped.sh -m 4G $PY .scratch/laue-review/brute_all.py PIF 1 12       # exhaustive >=2-match search
lean/capped.sh -m 4G $PY .scratch/laue-review/brute_all.py P 13 18        # (log brute_P13_30.log; stopped at P19 by old 1-cos test)
lean/capped.sh -m 4G $PY .scratch/laue-review/brute_all.py I 13 23        # (log brute_I13_40.log; stopped manually)
lean/capped.sh -m 4G $PY .scratch/laue-review/brute_all.py F 13 24        # after switching to the cross-product test
lean/capped.sh -m 4G $PY .scratch/laue-review/brute_all.py P 19 26        # log brute_P19_26.log
lean/capped.sh -m 4G $PY .scratch/laue-review/shell.py                    # log shell.log; B0, Z, all 300 cells
lean/capped.sh -m 4G $PY .scratch/laue-review/lsc.py formula|classes|enum
lean/capped.sh -m 4G $PY .scratch/laue-review/lsc.py direct 2500,10000,40000,160000      # log direct.log
lean/capped.sh -m 4G $PY .scratch/laue-review/lsc.py directIF 10000,40000,160000 3,5,15,21
lean/capped.sh -m 4G $PY .scratch/laue-review/misc.py                     # s=3,5,7,9 enumeration; N<=4s; README win claims
lean/capped.sh -m 4G $PY .scratch/laue-review/sec3.py P5 P10 P14 I6 I12 I20 F4 F11 F24
lean/capped.sh -m 4G $PY .scratch/laue-review/quatscan.py 3000
lean/capped.sh -m 4G $PY .scratch/laue-review/tol.py 10 ; ... tol.py 3
lean/capped.sh -m 4G $PY .scratch/laue-review/highindex.py                # indexing-rule scope; Section 1 index/Smith
lean/capped.sh -m 4G python3 results/laue-wrong-orientation/verify.py     # authors' verifier, passes in 12 s
```
