# Phantom grains and per-pattern certificates: proofs

claude-opus-5-5, 2026-11-29. Labels: **[Lean]** proved in `Check.lean` (theorem name given);
**[paper]** written proof below, not formalized; **[computed]** exact computer-assisted step in
`verify.py` (integer and rational arithmetic unless marked "float"); **[sampled]** statistics over
random poses, no completeness claim. Conventions follow `results/laue-wrong-orientation/PROOF.md`
(cited below as WO), `results/laue-two-cutoff-certificate/` and `results/laue-angular-exclusion/`
(cited as AE).

## 0. Setting

*Lines and lists.* A line is a primitive integer vector `h` up to sign. For the list type
`X ∈ {P, I, F}` put `w(h) = 1` if `h` satisfies the reflection condition (P: always; I: `h₁+h₂+h₃`
even; F: all entries of equal parity) and `w(h) = 2` otherwise, and `H(h) = w(h)² |h|²`, the
squared length of the first allowed harmonic. The list is `L_M = {h : H(h) ≤ M}`.

*Grains and relatives.* An orientation is a rotation `G` (crystal to laboratory); a grain with
orientation `G` predicts the laboratory lines `G·L_M`. Grains `G` and `Gg` (`g ∈ O`, the 24 proper
cubic rotations) predict the same lines, so a *grain class* is a right coset `G·O`. Fix a candidate
(phantom) `Q` and a finite set `S` of present grains, none in `Q·O`. Write `R = Q⁻¹G` for the
relative rotation of a present grain. The phantom line `v ∈ L_M` (crystal coordinates of `Q`) is
*explained* by `G` when the same laboratory line is predicted by `G`, i.e. `R⁻¹v` spans a line of
`L_M`. Put

    A_M(R) = {v ∈ L_M : R⁻¹v ∈ L_M as a line},   c_M(S) = |∪_{R∈S} A_M(R)| / |L_M|.

`A_M(Rh) = A_M(R)` for `h ∈ O`, and `A_M(gRg⁻¹) = g·A_M(R)` for every signed permutation `g`
(proper or not), since `L_M` is invariant under all 48. So `c_M` is invariant under conjugating `S`
by the full cubic group `O_h`. For `|S| = 1` this is the score of WO.

*Rational relatives.* If `R` is rational with least denominator `s` (the coincidence index Σ, always
odd), `B = sR` is an integer matrix of content one with Smith invariants `1, s, s²` (WO §1). For a
primitive `v` put `g_R(v) = gcd(Bᵀv)` and `r_R(v) = g_R(v)/s`. Then `R⁻¹v = Bᵀv/s`, the primitive
image is `Bᵀv/g`, and (odd `s` preserves the parity class, WO §4)

    H(prim R⁻¹v) = H(v) / r_R(v)²,   so   v ∈ A_M(R)  ⇔  H(v) ≤ M·min(1, r_R(v))²   (v ∈ L_M).   (0.1)

`r_R(v) = ∏_{p^a ∥ s} p^{V_p − a}` with `V_p = min(2a, v_p(g_R(v)))`, and `V_p` depends only on
`v mod p^{2a}`.

## 1. The limit law for unions

**Theorem 1 [paper].** For every finite `S`, `c(S) = lim_{M→∞} c_M(S)` exists and equals

    c(S) = E[ min(1, max_{R ∈ S rational} r_R(v))³ ],

the expectation over `v` uniform on residues modulo `N = ∏ s_R²` that are primitive at every prime of
`N`. Irrational members contribute nothing. The value is the same for the P, I and F lists. The
local variables at different primes are independent.

*Proof.* An irrational `R` explains `O(M)` lines (WO §3: frame-free sets lie in a plane plus a line),
against `|L_M| ≍ M^{3/2}`. For the rational members, (0.1) says `v` is explained iff
`|v| ≤ √M·min(1, ρ(v))/w(v)` with `ρ = max_R r_R`, which depends only on `v mod N`. Primitive
vectors in growing balls are equidistributed among the primitive residue classes mod `N`, and the
proportion in the ball of radius `t√M` is `t³` of that in radius `√M`; this is the equidistribution
lemma of WO §2 (stated and sketched there; its referee checked it numerically). For I and F apply it
inside each parity class; `w` is the same for `v` and its images and the odd primes are
independent of the parity class by the Chinese remainder theorem (WO §4). Independence across
primes is the Chinese remainder theorem. ∎

The numerical check `verify.py` D compares direct counts at `M = 1600` (111,481 lines) with the
limits below (agreement to 0.002).

## 2. Tangent lines and domination

**Lemma 2.1 (rank one mod p) [paper; computed for p ≤ 13].** If `p | s` then `B ≡ u wᵀ (mod p)` for
nonzero `u, w` with `u·u ≡ w·w ≡ 0`. Hence `V_p(R, v) ≥ 1 ⇔ u·v ≡ 0 (mod p)`: `v mod p` lies on the
tangent line at `u` of the conic `x²+y²+z² = 0` in `P²(F_p)`.

*Proof.* The Smith form gives rank one mod `p`, so `B ≡ uwᵀ`. `BBᵀ = s²I ≡ 0` gives
`(w·w)uuᵀ ≡ 0`, so `w·w ≡ 0`; `BᵀB ≡ 0` gives `u·u ≡ 0`. Finally `Bᵀv ≡ w(u·v)`. ∎

We call `u` (projectively) the *tangent point* of `R` at `p`. `verify.py` C checks, for
`p = 3, 5, 7, 11, 13`, that the `p+1` grain classes of index `p` have pairwise distinct tangent
points, which therefore run through all `p+1` points of the conic **[computed]**. For `p = 3` the
conic points are the four body diagonals `(±1, ±1, 1)` and the classes are the four Σ3 twins.

**Lemma 2.2 (domination, every cutoff) [paper; computed at M = 100].** Let `R′` have index `p^a`
(`a ≥ 1`) with tangent point `u`, and let `R_u` be an index-`p` relative with tangent point `u` (one
exists for every conic point when `p ≤ 13`, by the check above). Then `A_M(R′) ⊆ A_M(R_u)` for every `M`
and every list type.

*Proof.* Let `v ∈ A_M(R′)`. If `u·v ≡ 0 (mod p)` then `V_p(R_u, v) ≥ 1`, so `r_{R_u}(v) ≥ 1` and
`v ∈ A_M(R_u)` by (0.1). Otherwise `V_p(R′, v) = 0`, so (0.1) gives `p^{2a}H(v) ≤ M`; also
`V_p(R_u, v) = 0` and `R_u` needs only `p²H(v) ≤ M`. ∎

`verify.py` B checks `A_100(R′) ⊆ A_100(R_u)` for all 234 grain classes of index 9, 25 and 27 on the
P, I and F lists. Consequences: (i) any family of relatives whose indices are powers of 3 explains,
at every cutoff, no more than the twins at its tangent points, hence no more than the four twins;
(ii) in the scenario table below, a phantom whose only Σ3 relation is to one present grain gets
nothing from present grains of index 9 or 27 with the same tangent point.

## 3. Twin variants

**Theorem 2 [Lean: `twin_explained`, `union_explained`].** Let `T_a` be the half turn about the body
diagonal `a` (the twin class of `a`). For a primitive phantom line `v ∈ L_M` (any list type):

    v ∈ A_M(T_a)  ⇔  3 | a·v   or   9H(v) ≤ M.

For a set `D` of diagonals, `v` is explained by some `T_a`, `a ∈ D`, iff `3 | a·v` for some
`a ∈ D` or `9H(v) ≤ M`.

The Lean statement avoids gcds: a line is on the list iff it carries a nonzero allowed integer
vector `z` with `|z|² ≤ M` (`ShortBy k M 1`), and `9H(v) ≤ M` is `ShortBy k M 9 v`
(`shortBy_iff` identifies the two forms). The proof uses `twinB_twinB` (`B_a² = 9I` for
`B_a = 2aaᵀ − 3I = 3T_a`), `nrm_twinB` (`|B_a v|² = 9|v|²`), parity invariance (`B_a ≡ I mod 2`), and
`primitive_twinB`: if `3 ∤ a·v` then `B_a v` is primitive (`9` and the first entry of `B_a v`,
which is prime to 3, both lie in the ideal of its entries).

**Corollary 2.1 (finite counts) [Lean: `counts_P20` … `counts_F100`].** The number of the phantom's
lines explained by `j` twin variants equals `#{v ∈ L_M : v mod 3 ∈ ∪_{a∈D} a^⊥}` plus
`#{v ∈ L_{⌊M/9⌋} : v mod 3 ∉ ∪ a^⊥}`. Kernel evaluation gives:

| list, M | lines | 1 twin | 2 twins | 3 twins | 4 twins |
|---|---:|---:|---:|---:|---:|
| P, 20 | 157 | 55 | 89 | 111 | 121 |
| P, 50 | 625 | 205 | 339 | 427 | 469 |
| P, 100 | 1729 | 577 | 955 | 1207 | 1333 |
| I, 20 | 85 | 31 | 50 | 63 | 70 |
| I, 50 | 325 | 109 | 183 | 231 | 253 |
| I, 100 | 889 | 295 | 491 | 621 | 685 |
| F, 20 | 49 | 16 | 27 | 33 | 34 |
| F, 50 | 133 | 43 | 70 | 88 | 97 |
| F, 100 | 433 | 139 | 227 | 289 | 325 |

`lines_spec`, `lines_complete` and `test_iff` connect the kernel-evaluated lists with the
definitions (every canonical primitive line with `H ≤ M ≤ r²` is listed, each listed vector is
primitive and on the list, and the decidable test is the explanation predicate).

**Corollary 2.2 (limits) [paper from Theorem 1 + Lean `planes_card`].** For `k` distinct twin
classes,

    c = |∪_{a∈D} a^⊥ ⊆ F₃³| / 27 = 9/27, 15/27, 19/27, 21/27   (k = 1, 2, 3, 4).

*Proof.* With `U = ∪ a^⊥` (a union of `k` planes through 0 in `F₃³`), Theorem 2 and Theorem 1 give
`c = P + (1 − P)/27` with `P = (|U| − 1)/26` the probability that a residue primitive at 3 lies in `U`.
This simplifies to `|U|/27`. `planes_card` evaluates `|U| = 9, 15, 19, 21`. ∎

Projectively: four tangent lines of a conic over `F₃`, no three concurrent, cover `4, 7, 9, 10` of the
13 points; the three points off all four are the coordinate classes `±eᵢ` (Lean `off_planes`), the
interior points of the conic. The phantom lines never explained by the four twins (in the limit,
6/27 = 2/9 of them) are those with `v ≡ ±eᵢ (mod 3)` and `9H(v) > M`.

## 4. The extremal problem in the limit

Let `c*(k) = sup{c(S) : |S| = k}` (present grains distinct, none equivalent to `Q`).

**Theorem 3 [paper + computed].** `c*(1) = 1/3` (WO), `c*(2) = 5/9`, `c*(3) = 19/27`, `c*(4) = 7/9`.
For `k = 2, 3, 4` the supremum is attained, and only by `k` distinct twin classes of `Q`.

*Proof.* (a) *Reduction.* For `R ∈ S`, `c(S) ≤ c(S∖R) + L(s_R)` (union bound before the limit), where
`L(s)` is the single-relative limit of WO §2, `L(s) ≤ p^{−a}` for each `p^a ∥ s`. Hence a `k`-set
containing a member with `L(s) < c*(k) − c*(k−1)` has `c(S) < c*(k)` (strictly), given the value
`c*(k−1)` already proved. With `q(s)` the largest prime-power factor of `s`, `L(s) ≤ 1/q(s)`, so only
indices built from prime powers `≤ 1/(c*(k) − c*(k−1))` can matter; computing `L(s)` exactly for those
**[computed, `verify.py` E]** leaves the indices `{3}` for `k = 2`, `{3, 5}` for `k = 3`, and
`{3, 5, 7, 9, 11, 13, 15}` for `k = 4`. (`L(7) = 1/7 < 4/27`; `L(13) = 1/13 > 2/27`;
`L(15) = 7/93 > 2/27`; `L(21) = 61/1197 < 2/27`.)

(b) *Prime powers.* By Lemma 2.2 a member of index 9 is dominated by the twin with its tangent point:
replacing it by that twin `T_u` does not decrease `c` (replace index-9 members one at a time). If `T_u` is already in `S`, the index-9 member
contributes nothing and `c(S) ≤ c*(k−1) < c*(k)`. Otherwise, if `c(S) = c*(k)`, the replaced set attains
`c*(k)` and is therefore `k` distinct twins by (c), so `S` is `k − 1` twins plus the index-9 member `R′`;
but then `c(S) < c(S′)`: on the residues `v ≡ u (mod 3)` with `V₃(R′, v) = 1` (positive probability;
such residues exist mod 81 for all 12 index-9 classes, `verify.py` B) `R′` gives `1/27`, `T_u` gives
`1`, and the other twins give `1/27` because the conic point `u` lies on no other tangent line. So
maximizers contain no index-9 member. (The numpy enumeration in NOTES.md also scores
the index-9 classes directly and agrees.)

(c) *Exhaustion [computed].* The remaining classes are the 4 twins, 6 classes of index 5 and 24 of
index 15 (the "(3,5)-part"), and classes of index 7, 11, 13. A class of prime index `p ≥ 7` interacts
with the rest only through the event "`v mod p` lies on its tangent line" (probability per class
`(p+1)/(p²+p+1)`, union of `m` distinct tangent lines `(m(p+1) − m(m−1)/2)/(p²+p+1)` since no three
tangents of a conic over `F_p`, `p` odd, are concurrent), and contributes `p^{−3}` otherwise; it is
independent of the 3- and 5-adic variables. So `c(S) = E max(X, Y₇, Y₁₁, Y₁₃)` with `X` the
(3,5)-part, computed exactly by 3- and 5-adic refinement of the residues. `verify.py` E enumerates
every (3,5)-part subset up to `O_h`-conjugation and every split of the remaining members over
`p = 7, 11, 13` (1, 9 and 3,009 configurations for `k = 2, 3, 4` after the reduction and the domination
cut; the independent numpy enumeration of NOTES.md, which keeps index 9 and does not use the reduction,
scores 71, 858 and 9,291 configurations and finds the same maxima). The maximum is `5/9`, `19/27`, `7/9`, attained only by distinct twins; the runners-up are `43/93`
(twin + Σ5), `179/279` (two twins + Σ5) and `637/837` (three twins + Σ5). ∎

**Proposition 4.1 (no finite set explains everything) [paper].** Let `P(S)` be the set of primes
dividing some index in `S`, and `ι_p = p(p−1)/(2(p²+p+1))`, the proportion of primitive residues mod `p`
at interior points of the conic. Then

    c(S) ≤ 1 − (26/27) ∏_{p ∈ P(S)} ι_p < 1,   and   sup_k c*(k) = 1.

*Proof.* An interior point lies on no tangent line. If `v mod p` is interior for every `p ∈ P(S)`, then
by Lemma 2.1 every `V_p = 0`, so `r_R = 1/s_R ≤ 1/3` and the integrand is at most `1/27`. By
independence these `v` have probability `∏ ι_p`. For the supremum, take one relative of index `p` for each
odd prime `p ≤ P` (a primitive integer quaternion of norm `p` exists by Lagrange's four-square theorem and
gives a rotation of index `p`). A residue on its tangent line is fully covered, with probability
`(p+1)/(p²+p+1) > 1/(p+1)` per prime, independently, so `c ≥ 1 − ∏_{p≤P} (1 − 1/(p+1)) → 1` because
`Σ 1/p` diverges. ∎

This is the bound proposed in lead EXP-01, item 3, with its proof completed; the remark there that
"any collection of Σ3 relatives explains at most 7/9" is trivial as stated (there are only four Σ3
classes), and the correct strengthening is Lemma 2.2: no family of relatives of 3-power index, of any
size, explains more than the four twins, at any cutoff.

## 5. Twin-cluster scenarios (exact limits) [computed]

`P` = a parent orientation, `T_i` its four twin variants (half turns about the diagonals).

| present grains | phantom | indices relative to the phantom | c |
|---|---|---|---:|
| T1, T2 (a Σ9 pair) | P | 3, 3 | 5/9 |
| T1, T2, T3 | P | 3, 3, 3 | 19/27 |
| T1, T2, T3, T4 | P | 3, 3, 3, 3 | 7/9 |
| P, T1 | T2 (sibling) | 3, 9 | 1/3 |
| P, T1 | T1T2 (twin of the twin) | 9, 3 | 1/3 |
| P, T1, T2 | T3 | 3, 9, 9 | 1/3 |
| P, T1, T2 | T1T2 | 9, 3, 27 | 1/3 |
| P, T1, …, T4 | T1T2 | 9, 3, 27, 27, 27 | 1/3 |
| T1T2, T1T3 | T1 | 3, 3 | 5/9 |
| T1T2, T1T3 | P | 9, 9 | 5/27 |

Searching all phantoms of index at most 13 relative to `P`, the largest coverage for present `{P, T1}`
and for present `{P, T1, …, T4}` is 1/3 [computed]. Reading of the table: two present grains that are
distinct twins of the phantom give at least 5/9 (Theorem 3 for `k = 2` is the maximum); a single present
twin together with present relatives of 3-power index *sharing its tangent point* gives exactly 1/3
(Lemma 2.2). The dangerous configuration is therefore a pair of present grains that are Σ9-related through
a twin connector which is not in the beam (the connector is the phantom), or several twins of an absent
parent. In both searched present sets every Σ9 pair has its connector (the parent) present, and no
phantom exceeds 1/3. A parent together with one of its second-generation twins `T1T2`, with `T1` absent,
is again a Σ9 pair with missing connector (`T1` is then a 5/9 phantom). The last row: two Σ9 relatives
with the same tangent point are dominated by one twin.

## 6. Finite cutoffs: exact maxima over all k-sets [computed]

Two exhaustive methods (`verify.py --finite`):

- *Seed and threshold* (large lists). Every rotation explaining more than `t = max(B₀, Z+1)` lines is
  rational and arises from two matches in one ordered shell pair (WO §5; `B₀` = number of compatible
  shell pairs, `Z+1` bounds irrational rotations by the plane argument of WO §3). All such grain
  classes are generated from the seeds and their left `O`-translates; the exact maximum over `k`-sets of
  these is found by branch and bound with exact bitsets. A `k`-set using `j` other members is bounded by
  `best_{k−j} + j·t`; where this is below the maximum found, the maximum is exact over all `k`-sets.
- *All rotations* (lists up to 160 lines). Every rotation with at least two explained lines is
  enumerated from pairs of source and target frames with equal signed Gram data (signatures as in
  WO §5, exact for irrational rotations), the target's first line reduced by `O` on the right (which does
  not change `A_M`); rotations with one explained line can add any single line.

Exact maxima (number of the phantom's lines explained by the best `k` present grains):

| list, M | lines | k = 1 | k = 2 | k = 3 | k = 4 | method |
|---|---:|---:|---:|---:|---:|---|
| P, 10 | 61 | 19 | 32 | 42 | 49 | all rotations |
| P, 20 | 157 | 55 | 89 | 111 | 121 (also 3 twins + Σ7) | all rotations |
| P, 30 | 313 | 109 | 181 | 229 | 253 | seed |
| P, 50 | 625 | 205 | 339 | 427 | 469 | seed |
| P, 100 | 1729 | 577 | 955 | 1207 | 1333 | seed |
| I, 10 | 33 | 7 (Σ5) | 13 (Σ5 pairs) | 19 | 24 | all rotations |
| I, 20 | 85 | 31 | 50 | 63 | 70 (also 3 twins + irrational) | all rotations |
| I, 30 | 157 | 55 | 92 | 117 | 130 | seed |
| I, 50 | 325 | 109 | 183 | 231 | 253 | seed |
| I, 100 | 889 | 295 | 491 | 621 | 685 | seed |
| F, 10 | 13 | 5 (irrational) | 8 | 11 | **13 (all)** (three irrational + a twin) | all rotations |
| F, 20 | 49 | 16 | 27 | 33 (also 2 twins + Σ5) | **38** (3 twins + Σ5; 2 twins + 2 Σ5) | all rotations |
| F, 30 | 73 | 25 | 41 | 52 | 58 (also 3 twins + Σ5) | all rotations |
| F, 50 | 133 | 43 | 70 | 88 | 97 | seed |
| F, 100 | 433 | 139 | 227 | 289 | 325 | seed |

Unless stated, the maximizers are exactly the `k` distinct twin classes. At F, M = 20 the four twins
explain only 34 lines while three twins and a Σ5 explain 38: at small cutoffs the twins lose the
`9H ≤ M` lines, so the limit ranking need not hold. At F, M = 10 (13 lines) four grains explain the whole
list. Every row was produced by `verify.py --finite` (about 3 minutes in all); the seed rows additionally
pass the residual check (each `k`-set with `j` low-scoring members is bounded by the union of its other
members plus `j` times the largest residual gain, computed by `residual_gain`).

## 7. Tolerance

**7.1 Tiny tolerance: the exact tables transfer [paper].** Let `ε < 1/(4M⁴)` (equal cutoffs). By
WO §6 any set of lines matched within `ε` by one present grain has the signed Gram matrix of an exact
configuration, and there is an exact rotation `S_i` matching all of them with
`d(R_i, S_i) ≤ π(2+4M)ε/(2√2)`. If every present grain is at angle at least `δ` from `Q·O` with `δ`
larger than this radius, then `S_i ∉ O`, and the phantom's tolerant score is at most the exact
`k`-set maximum of §6. This tolerance is unrealistically small (2.5·10⁻⁹ rad at `M = 100`).

**7.2 Realistic tolerance [paper].** (a) Union bound: if every present grain is at least `δ` from `Q`
(mod `O`), the phantom's tolerant score is at most `Σ_i B_ε(M, M′, δ)` with the single-grain tables
of AE. (b) Near a twin configuration the exact union is sharp: if each present grain lies within the
near-twin zone of an exact twin `X_i` of `Q` (AE Corollary 3.3: `2 sin(η/2) + c_ε < min(sep, gap_X)`),
its tolerant matches form a subset of the exact match set `A(X_i)`, so the phantom's score is at most
`|∪ A(X_i)|`, the exact twin union of §3. A phantom near a twin cluster therefore scores at most the
Lean-checked counts, at tolerance as well.

## 8. Detector statistics [sampled]

Model of AE §7 (beam along x, 410 mm square at 510 mm above the sample, 7–30 keV, F lattice; exact
rational poses and exact ray and band tests). The phantom shows the lines of its list whose ray hits the
detector and whose first allowed harmonic is in the band; a shown line is explained when a present grain
has the same laboratory line with its own first allowed harmonic in the band. Numbers are in README.md;
they are frequencies over random poses, not worst cases. The certified single-grain worst cases of AE
(B^det = 5 for Ni at M = 50) give the union bound `5k` for `k` present grains, which exceeds the at most
9 lines ever visible at M = 50 already for `k = 2`: on this detector a count-only certificate cannot
exclude phantoms in a multigrain pattern, and the per-pattern certificate of §9 is needed.

## 9. Per-pattern certificate (T2)

*Score.* Observed spot normals `Y` (unit vectors, one per detected spot), predicted directions `H`,
chord tolerance `c = 2 sin(ε/2)`: `S(R) = #{y ∈ Y : ∃h ∈ H, chord(y, ±Rĥ) ≤ c}`. No visibility filter
is applied to predictions, which can only raise scores, so all upper bounds remain valid.

**Theorem 4 (soundness) [Lean: `cell_bound`, `certificate_sound`, `outside_of_score`,
`cell_of_trace`].** If every predicted direction moves by chord at most `d` between `R₀` and `R`, then
`S_c(R) ≤ S_{d+c}(R₀)`. If finitely many cells `(R_j, d_j)` cover a set `X` of orientations and each
passes `S_{d_j+c}(R_j) ≤ s₂`, then every orientation in `X` scores at most `s₂`, and every orientation
scoring more than `s₂` lies outside `X`. `cell_of_trace` gives the cell radius from the rotation angle:
`trace(R₀ᵀR) ≥ 3 − d²` implies chord at most `d` for every unit vector.

**Lemma 9.1 (Rodrigues boxes) [Lean: `rot_disp`, `unit_proj_lip`, `box_disp`, `rodrigues_box`; AE
Lemma 2.3].** In Rodrigues coordinates, every rotation in the cube of half-width `h` about `p₀` moves
every unit vector by chord at most `2√3·h` from its image under the centre rotation. Lean proves it in
quaternion form: for pure quaternions `p, p₀` with `‖p − p₀‖ ≤ d`, the rotations `x ↦ q x q⋆` by
`q = (1+p)/‖1+p‖` and `q₀ = (1+p₀)/‖1+p₀‖` differ on `x` by at most `2d‖x‖`; in the cube `d = √3 h`. The
proof: `q x q⋆ − q₀ x q₀⋆ = (q − q₀) x q⋆ + q₀ x (q − q₀)⋆` with multiplicative norms, and radial
projection onto the unit sphere is 1-Lipschitz outside the open unit ball (`unit_proj_lip`). The cube `[−5/12, 5/12]³` contains the cubic fundamental zone
(`|p_i| ≤ √2 − 1`), so boxes covering it cover all orientations modulo `O`.

**Algorithm.** Boxes are refined while their inflated bound is at least `τ`; boxes below `τ` are
certified (every orientation in them explains at most `τ − 1` spots); boxes reaching the minimum
half-width are kept. The kept leaves are clustered modulo `O` into regions; each region gets a lower
bound (the score of a sampled leaf-centre orientation at tolerance `c`, evaluated in floating point) and
an upper bound (the largest inflated leaf bound). Certified statement: *every orientation explaining at least `τ` spots lies in one
of the listed regions.* For a single reported grain the certificate is "unique within the region
radius" when its lower bound exceeds `τ − 1` and every other region's upper bound. Arithmetic is
IEEE double with an outward margin `10⁻⁹` on every cosine test (as in AE); this is not interval
arithmetic.

**What is new and what is not.** The cell lemma itself is classical (Hartley–Kahl 2009; it is also the
"branch looseness" bound of Seret et al. 2022, who use it to collect candidate matches inside each
branch). What is not in those works, as far as our search went, is the use of the bound on the
*count*, giving a certificate that lists every orientation explaining at least `τ` spots, and its use
to expose phantoms (§§3–5): a phantom region appears in the list with its score, and its *unique
support* (spots explained by it and by no other listed region) is the discriminating quantity.

## 10. TRF-03: the exact-rank statements [paper; checked in `verify.py` F]

*Linearised model (the lead's).* A lattice rotation `exp([ω])` moves the reciprocal direction `n` to first
order by `ω × n`, which ignores the component of `ω` along `n`; the white-beam spot of `n` therefore records
the projection of the rotation distribution `ρ` along `n` (up to an invertible linear map in the detector),
and all harmonics of `n` give the same projection.

**Proposition 10.1.** Let `P_i = I − n_i n_iᵀ` for unit `n_i`, and `Φ(Σ) = (P_iΣP_i)_i` on symmetric 3×3
matrices (the second moments of the projections). (a) For two non-parallel directions the kernel of `Φ` is
spanned by `n₁n₂ᵀ + n₂n₁ᵀ` (rank 5). (b) For three pairwise non-parallel directions `Φ` is injective
(rank 6), coplanar or not.

*Proof.* `P₁ΣP₁ = 0` iff `Σ = n₁aᵀ + an₁ᵀ` for a unique `a` (the map `a ↦ sym(n₁aᵀ)` is injective and its
image has dimension 3, the codimension of the condition). Then
`P₂ΣP₂ = (P₂n₁)(P₂a)ᵀ + (P₂a)(P₂n₁)ᵀ`, and for real vectors `xyᵀ + yxᵀ = 0` with `x ≠ 0` forces `y = 0`
(apply it to `x`: `x(y·x) + y|x|² = 0` makes `y` parallel to `x`, and then `2λxxᵀ = 0`). Since
`P₂n₁ ≠ 0`, `P₂a = 0`, so `a = t n₂` and `Σ = t(n₁n₂ᵀ + n₂n₁ᵀ)`, which (a) shows lies in the kernel. For
(b), `P₃ΣP₃ = t·sym(P₃n₁ (P₃n₂)ᵀ)` with both factors nonzero, so `t = 0`. ∎

So the lead's claims 2 and 3 are correct as stated (three spots, pairwise non-parallel normals, no further
condition). The `k + 1` count for `k` atoms is Heppes's theorem (1956; Rényi 1952 in the plane), quoted from
the lead and not re-read here; the parallelogram switch `{0, n₁+n₂}` versus `{n₁, n₂}` is the standard
two-direction switching component and is checked in the lead's script. The blur, linearisation and strain
questions (G1–G3) were not attempted.
