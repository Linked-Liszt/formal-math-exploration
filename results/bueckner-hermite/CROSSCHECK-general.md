# Referee report: PROOF-general.md (Bueckner's conjecture, general degree)

Referee: claude-opus-5-5 (review sub-agent, run "referee-r4"), 2026-11-29.
Status: complete. Verdict in §6.

## 0. First finding: what PROOF-general.md actually claims

The assignment describes PROOF-general.md as "claiming the conjecture for all degrees". It does not.
Read as written, it claims:

- G1 (reduction of the w^{2n-2} column to a rational identity in net root data), every degree;
- G2 (structure theorem: k_A = k_B, disjoint class sets, relation (2), two polynomial identities), every degree;
- G3 (k = 1 impossible), every degree;
- G4 (corollary: roots with at most three distinct nonzero squares => only trivial partners), every degree;
- G5 (k = 2 impossible when one side has net weights (1,1)), every degree;
- G6 (all degrees <= 5 settled; degree 6 reduced to one weight pattern; a list of open degree-7 patterns).

The all-degree statement is explicitly left open as the "second-coefficient conjecture" (§5), which the
file says would imply Bueckner's conjecture. The README's own summary agrees ("The conjecture for
general degree remains open"). So there is no claimed proof of the full conjecture to referee; this
review checks the partial results G1-G6 and the claimed implications.

## 1. The statement, from the source

Source read: Bonami, Garrigós, Jaming, "Discrete radar ambiguity problems", arXiv math/0509031, local text
copy of the arXiv HTML at `.scratch/bueckner-hermite/bgj.txt` (fetched by the quartic run 2026-11-28; I made
no new fetch; in it I read the abstract, the introduction with Problem 2, eq. (4) and the conjecture, all of
§2 including Lemmas 2.1–2.2, Remark 2.3, Theorem 2.4's proof and Prop. 2.5, and the conclusion). Bueckner's GE report
67-C-456 is not reachable (the quartic run searched for it; I did not repeat that).

What the source says (my paraphrase):

- Radar ambiguity function A(u)(x,y) = ∫ u(t) conj(u(t−x)) e^{iyt} dt (eq. (2)). Partners: v with
  |A(u)| = |A(v)| on all of R² (eq. (3)).
- Trivial partners (eq. (4)): v(t) = c e^{iβt} u(t−α) and v(t) = c e^{−iβt} u(−t−α), |c| = 1, α, β real.
  Complex conjugation is NOT among the trivial partners.
- Conjecture [Bu]: if u is a Hermite function, u(t) = P(t) e^{−t²/2} with P a polynomial (any degree),
  then every partner is trivial.
- Lemma 2.1: every partner of such u is, after a trivial transformation, Q(t) e^{−t²/2} with deg Q = deg P.
- Lemma 2.2: with 𝒫 = Bargmann image of P, partnership is equivalent to the algebraic identity (14)
  A_𝒫(z,w) A_𝒫(−z,−w) = A_𝒬(z,w) A_𝒬(−z,−w), A_𝒫(z,w) = Σ_{m=0}^{n} 𝒫^{(m)}(z) 𝒫^{*(m)}(w)/m!,
  𝒫*(w) = conj(𝒫(conj w)). Trivial algebraic partners: c𝒫 and c𝒫̌, |c| = 1, 𝒫̌(z) = (−1)^n 𝒫(−z).
- Remark 2.3: WLOG both monic. (I checked: A_{λ𝒫} = |λ|² A_𝒫, and the top coefficient forces
  |β_n| = |α_n|; dividing by the leading coefficient is harmless.)

So the algebraic form of the conjecture, in degree n, is: **monic P, Q of degree n with
A_P A_{P̌} = A_Q A_{Q̌} imply Q ∈ {P, P̌}.** I also checked A_{P̌}(z,w) = A_P(−z,−w) by hand
((P̌)^{(m)}(z) = (−1)^{n+m} P^{(m)}(−z), and the same for the starred factor, so the signs cancel).

Comparison with PROOF-general.md: its notation (P = AB, Q = AB̌, F̌ = (−1)^{deg F} F(−z), relation (1)
= BGJ (20), relation (2) = BGJ (19)) is the source's, and every theorem in it is a statement about the
algebraic problem above with no extra hypothesis on P beyond what each theorem names. **No mismatch in the
objects, the degree parameter or the trivial symmetries.** The degree parameter n in (1) and (G1) is the
true degree deg P = deg A + deg B, and the proofs use only n > 0. The one place where the reading needs
care is that (G1) is then studied as a function of a free real parameter n (scaling, padding); that is
legitimate because the theorems only use n > 0 (see §2, G1).

The reduction "Bueckner's conjecture ⇐ algebraic statement" is BGJ Lemmas 2.1–2.2 (cited, not re-proved;
PROOF.md re-derives the normalisations; the coordinator accepted it for degree four). I did not re-check
the uncertainty-principle input to Lemma 2.1 (BGJ cite [BDJ, Prop. 6.2]).

## 2. Step-by-step check of PROOF-general.md

Scripts: `.scratch/referee-r4/b_partA.py` (column identity, exact), `.scratch/referee-r4/b_partB.py`
(every displayed identity of §§2–4, symbolic). Both written by me from the definitions, not from the run's
`verify5.py`.

**Relation (1) from the data.** Re-derived and computed. I built A_P from the derivative sum with exact
Gaussian-rational coefficients and took the w^{2n−2} column of M_P − M_Q directly, for 16 random splits
P = AB, Q = AB̌ in degrees 6–9 with repeated roots, zero roots and opposite pairs placed on purpose
(`b_partA.py 7 16`). In every case: the w^{2n} column of the difference is 0, the w^{2n−1} column is 0, and
the w^{2n−2} column equals exactly **−E** with E = nUV + 2āAǍV + 2b̄BB̌U. Relation (2): I re-derived by hand
that the z^{2k−2} coefficient of U is −2a (higher ones vanish), so the z^{2n−2} coefficient of E is
−4(āb + b̄a). Correct. (The split P = AB, Q = AB̌ always exists: I re-did the per-orbit multiplicity
allocation by hand; zero roots go to A.)

**§1, G1 (net data).** Correct. F'/F − F̌'/F̌ = Σ 2φ/(z² − φ²) is right because F̌ is monic with roots −φ;
dividing (1) by 4AǍBB̌ gives (G1) exactly; pairs and zero roots cancel from Φ and from the subleading
coefficient. Padding: (AΠ)'(ǍΠ) − (AΠ)(ǍΠ)' = Π²U and Π = Π̌ has zero subleading coefficient, so E → Π²E;
padding changes the true degree n, which is harmless only because of the scaling remark
(roots ↦ λ roots, n ↦ λ²n, λ real, preserves (G1); I checked this, and also that a unimodular rotation of
all roots multiplies (G1) by μ̄², so it is also preserved). So "can a net pattern satisfy (G1) with some
n > 0" is a well-posed question independent of n. Correct.

**§2, G2.** Correct, including the hidden steps:
- coprimality of Ũ_A and T_A: Ũ_A(τ) = c_τ s ∏_{τ'≠τ}(τ − τ') ≠ 0. Correct for any multiplicities.
- Part 1 (a = 0): Φ_A(nΦ_B + b̄) = 0 as rational functions; Φ_B → 0 at ∞ forces b̄ = 0 and Φ_B = 0;
  U = 0 gives (A/Ǎ)' = 0 and monicity gives A = Ǎ. Correct (this is BGJ Prop. 2.5 made explicit).
- Part 2: (nΦ_A + ā)(nΦ_B + b̄) = āb̄ is right; gcd(nŨ_A + āT_A, T_A) = 1 because n ≠ 0; so T_A divides
  nŨ_B + b̄T_B, which has degree exactly k_B and leading coefficient b̄. Not stated but needed and true:
  k_A ≥ 1, because k_A = 0 means Φ_A ≡ 0, hence a = −Σ c_τ s_τ = 0. Equality of k and the two identities
  follow; disjointness by evaluation at a common class; the t^{k−1} comparison gives −na = ā(σ_A − σ_B)
  and −nb = b̄(σ_B − σ_A), hence a/ā = −b/b̄. I re-derived all of this. Disjointness also has a one-line
  proof without k_A = k_B: at a common class τ the left side of the product identity is
  n²Ũ_A(τ)Ũ_B(τ) ≠ 0 and the right side is 0.
- The genericity table is commentary; I agree with it. "Under genericity k_A = deg A": correct (simple
  roots, none opposite, none zero, so each root is its own class with net count 1).

**§3, G3.** Correct. With a > 0 after rotation and b = iβ: n c s = ā(s² − u²), s = −a/c, u = −b/d gives
n = −a²/c² − β²/d² (`b_partB.py`, sympy solve). Net counts may be negative; only their squares enter.

**G4.** Correct as a paper argument. Every step is justified: a nontrivial partner gives a split with
A ≠ Ǎ and B ≠ B̌; G2.1 then gives ab ≠ 0; G2.2 gives k_A = k_B = k ≥ 1 and disjoint class sets inside the
set of nonzero root squares of P; at most three squares forces k = 1; G3 excludes it. No genericity enters.

**§4, the k = 2 reduction.** The formulas Ũ_A = −a(t − P_A), e_c = P/a², J_c = T(P)/P²,
L_c = T'(P)/P − T(P)/P², and the scale invariance of J, are verified symbolically (`b_partB.py`). The
derivation of the three conditions from G2 is correct (a monic quadratic in t is fixed by its value and
derivative at one point; (2) ⟺ b²/a² < 0 for b ≠ 0).
- **Gap (small, closable, does not affect G5).** "The relations are equivalent to three conditions" divides
  by P and is false as stated when P = 0; P = P_A = 0 does occur in shape space (c₂s₁ + c₁s₂ = 0, e.g.
  weights (2,1) with s₂ = −s₁/2). Repair: if P = 0, then s₂ = −(c₂/c₁)s₁ and a = −s₁(c₁² − c₂²)/c₁ > 0 make s₁,
  s₂ real; likewise u₁, u₂ are purely imaginary because b ∈ iR; the t-coefficient of T_B = T_A − n t gives
  n = (u₁² + u₂²) − (s₁² + s₂²) < 0. So P = 0 never occurs with n > 0, and the three-condition form is
  complete for n > 0 after adding this sentence. (In G5, P = s₁s₂ ≠ 0 automatically, so G5 is unaffected.)

**§4, G5.** Correct. Checked line by line:
- (1,1) side: L = 0 and e = 1/(4 − J) (symbolic). The existence of ρ is not needed (only necessity is used).
- (4 − J_d)e_d = Ñ/D̃ and n = −(d₂² − d₁²)θ(1 − θ²)/Ñ (symbolic). D̃ = 0 is excluded by P ≠ 0 *and* b ≠ 0
  (the factor d₁ + d₂θ is −b/u₁); the text cites only P ≠ 0. Cosmetic.
- C_M expansion, the three values and the leading coefficient (symbolic). M = d₂²t/s + 1/s > 0, and since
  every C_M with M > 0 has three real roots (sign pattern −, +, −, + at −∞, −d₁/d₂, −d₂/d₁, 0, +∞), θ is real
  even though M itself depends on θ. This is the key trick and it is sound.
- Real θ: the admissible ranges x < d₂/d₁ or 1 < x < d₁/d₂ come from θ(1 − θ²)/D̃ < 0, i.e. from *both*
  conditions combined; the text says "the first condition". Labelling slip only.
- First range identity and second range identity (symbolic), and the chain
  d₁d₂(x−1)⁴ < d₁(d₁−d₂)(x−1)³ < 4x(d₁−d₂)·d₁(x²−1) < 4x(d₁−d₂)(d₁x²−d₂) for 1 < x < d₁/d₂: I re-derived it.
- Equal weights d₁ = d₂ give n = 0. Correct.

**§5, G6.**
- G6.1 (degree ≤ 5): correct, and in fact stronger than stated: in degree ≤ 5 every k = 2 split has a side
  of total net weight 2, i.e. weights (1,1), so G2 + G3 + G5 settle degrees ≤ 5 on paper **without** BGJ
  Theorem 2.4 and without Lean. This is consistent with the Lean results in degrees 4 and 5 (the (2,1)
  instance of G5 is exactly case (iv) of PROOF-degree5.md, which Lean proves via the Möbius-equivalent
  variable ξ; I did not check the Möbius map).
- G6.2 (degree 6): the enumeration is correct (non-generic ⟹ ≤ 5 squares ⟹ k = 2; no (1,1) side ⟹ both
  sides have net weight 3 and there is no padding ⟹ pattern (2,1;2,1)). **The generic sextic rests on BGJ
  Theorem 2.4's second step** (bivariate factorisation), which neither the run nor I re-verified; the
  degree-6 claim "reduces to one pattern" is therefore conditional on that published proof.
- G6.3 (degree 7): the list of open patterns is complete (I re-enumerated: k = 2 with net sums (3,3) plus a
  zero root, or (3,4); k = 3 with (3,3) plus a zero root or (3,4)). Generic septics are excluded by G2 alone
  (odd degree), not by BGJ's second step.
- "At most five squares ⟹ trivial unless both sides have net weight ≥ 3": correct.
- The second-coefficient conjecture is stated as a conjecture; "it implies Bueckner's conjecture" is
  correct (with BGJ Lemmas 2.1–2.2). The X-reformulation and the all-ones k = 2 computation
  (P_A = s₁s₂ = u₁u₂, λP = 0) are correct. "Simple roots ⟹ all net counts ±1" uses disjointness: correct.

**§7.3 (formalisation claim).** Overstated: "with these [three pieces], G3 and G4 would be fully formal".
G3 yes. G4 additionally needs G2.1 (the a = 0 case) and the disjointness of class sets (or k_A = k_B), which
are not in Lean. Small, but a formalisation run should plan for it.

## 3. Computations: attempts to break the claims (my own scripts, `.scratch/referee-r4/`)

**k = 2, the real family (`b_partC.py`, floating point).** A structural point the run's numerics miss:
after rotating to a > 0 and setting a = 1, configurations with A-roots real and B-roots purely imaginary
(ρ, θ real) satisfy both reality conditions identically, so there the solution set of the k = 2 system is
a *curve*, not a set of points, and random Newton starts (the run's `reduced3.py`, `fsolve` on four real
equations whose Jacobian is singular along that curve) sample it only by chance. I therefore swept the
curve directly: ρ over ±10^u, u ∈ [−6, 6] (40,000 values), all real θ with J_d(θ) = J_c(ρ) (roots of the
cleared quartic, with spurious roots and forbidden points removed), and tested β = −e_c/e_d > 0 and
n = e_c(L_c − L_d) > 0. All 160 weight patterns with weights ≤ 4 (A-side symmetry ρ ↔ 1/ρ used):
**no point with both β > 0 and n > 0.** The largest value of min(β/(1+|β|), n/(1+|n|)) over all patterns
is −0.040; for the open degree-6 pattern (2,1;2,1) it is −0.152. Equal weights on both sides give n ≡ 0.
(A first pass reported "hits" at θ ≈ −1 ± 10⁻⁸ for equal B-weights; these were a spurious double root
θ = −1 of the cleared quartic, a forbidden point; removed by a residual check.)

**k = 2, general solutions (`b_partD.py`, floating point).** Independent formulation: unknowns are the net
roots s₁, s₂, u₁, u₂ themselves with a = 1 and n a free real unknown; residuals are the coefficients of the
two G2 polynomial identities (no use of J, e, L). Levenberg–Marquardt from random starts. Positive control:
it finds n < 0 solutions in most patterns, including the run's isolated value n ≈ −0.7723 for (1,1;2,1)
(also found by the run). Weights ≤ 2, 60 starts per pattern: no solution with n > 0. Structure found:
besides the real family there are further involution-fixed families (for (1,1;d) the family s₂ = s̄₁,
u imaginary, with n varying continuously in about (−0.61, −0.35), all negative, as G5 requires), and for
the open pattern (2,1;2,1) isolated non-real solutions of the form u_j = i s̄_j, b = ±i, with
n ≈ −1.7406 and n ≈ −0.2990. None has n > 0.

**k = 3 (`b_partD.py 3 40 k3`, floating point).** Same formulation with three classes per side (12 real
residuals, 11 unknowns), 40 starts per pattern. A positive control the run did not have: for
(2,1,1;1,1,1) the solver finds genuine solutions (n ≈ −0.3439 and n ≈ −0.1674), and for (2,1,1;1,2,1) one
(n ≈ −0.2830), where the run reported "no solution in 150 starts". So the k = 3 system does have solutions
in some patterns and random-start searches miss them; the run's k = 3 "no solution" results are weak
evidence, as the run itself says. (1,1,1;1,1,1) and (1,1,1;2,1,1): no solution found in 40 starts (the
latter is the mirror of (2,1,1;1,1,1), so this is a miss, not an absence). Eleven patterns in all:
(1,1,1;1,1,1), (1,1,1;2,1,1), (2,1,1;1,1,1), (2,1,1;2,1,1), (2,1,1;1,2,1), (1,1,1;3,1,1),
(1,1,1;2,2,1), (3,1,1;1,1,1), (2,2,1;2,2,1), (3,2,1;3,2,1), (3,2,1;1,2,3). Solutions were found in seven
of them, with n between −1.03 and −0.06. **No solution with n > 0 in any k = 3 pattern tried.** (For k = 3
there is again a real family on which the reality conditions hold identically; I did not sweep it.)

**Full data, exact collision search (`b_partE.py`).** For an orbit multiset (classes s² with total
multiplicities, plus zero roots), every monic P with those orbits is a sign distribution, and every partner
of P lies in the same family; I computed the full bivariate data M_P = A_P(z,w)A_P(−z,−w) for every
distribution modulo two primes p ≡ 1 (mod 4) near 2^26 (i ↦ √−1 mod p; P* built from conjugated roots,
so the reduction is a ring homomorphism), grouped distributions by data, and flagged any group other than
{P, P̌}. Positive control: the modular M equals the exact sympy M term by term on a degree-7 example with
a zero root and a repeated root, and trivial pairs group together (`b_partE_test.py`). Class
representatives: 11 Gaussian integers with distinct squares {1, i, 1±i, 2, 2i, 2±i, 1±2i, 3}.
- G4 domain (≤ 3 classes, every multiplicity vector, any number of zero roots), degrees 6, 7, 8:
  22,066 families, 518,496 polynomials, **no nontrivial collision**. This tests the G4 theorem directly,
  on full data.
- 4–5 classes (multiplicities ≤ 3, any zero roots, first 7 representatives), degrees 6–8: 4,998 families,
  273,651 polynomials, **no nontrivial collision**. This includes the open degree-6 pattern (2,1;2,1) on
  this lattice of roots.
Equal data are equal modulo every prime, so the modular test cannot miss a true collision; a modular
collision would have been re-checked exactly, and none occurred.

**The run's own verifier.** `verify5.py` re-run 2026-11-29: all parts pass in 15.0 s, with the counts in
the README (degree 5: 10,283 candidates, exactly the 1,578 trivial ones equal; degrees 6–8: 7,007, 16,445,
35,750 candidates, none nontrivial passing the w^{2n−2} column).

## 4. CheckGeneral.lean: what it proves

Checked from `lean/` with `./capped.sh -m 8G lake env lean ../results/bueckner-hermite/CheckGeneral.lean`
(2026-11-29): exit 0, only linter warnings (unused simp arguments), seven `#print axioms` reports, each
exactly `[propext, Classical.choice, Quot.sound]`. grep finds no `sorry`, `admit`, `native_decide`,
`axiom`, `unsafe`, `implemented_by` (Check.lean and Check5.lean also have none; they only raise
`maxHeartbeats`).

In plain words:

- `ambiguity P` is Σ_{m ≤ natDegree P} (1/m!) P^{(m)}(z) · (P*)^{(m)}(w), with P* the coefficient-conjugate,
  as a polynomial in w over C[z]. `magnitude P = ambiguity P * ambiguity (P.comp (−X))`; I checked by hand
  that A_{P(−X)}(z,w) = A_P(−z,−w). Both match BGJ's definition.
- `col_top`, `col_sub1`, `col_sub2`, `topProduct`: the three top w-columns of A_P and the w^{2N}, w^{2N−2}
  columns of a product, in every degree. Proved.
- `splitEdgeGeneral` / `secondColumn_of_magnitude`: for N = n + 2 ≥ 2, if the four products AB, ED, AD, EB
  have degree N, leading coefficient 1, and the stated subleading and sub-subleading coefficients
  (±(a ± b), c + d ± ab), and the reflection relations hold, then equality of the data implies relation (1)
  with degree parameter N. These hypotheses are the true coefficients of a genuine split with E = Ǎ,
  D = B̌ (I re-derived them), so the hypotheses are satisfiable and not vacuous; but they are hypotheses.
- `singleOrbit`, `orbitGeneral`, `orbitTrivial`, `wrZero`, `residue`: for any real n > 0, if
  A = (X − w)^{j+1}Π and the second factor of the A-side is (X + w)^{j+1}Π (Π arbitrary nonzero; it equals
  Ǎ when Π is reflection-invariant), with a := −(j+1)w, and B, D are arbitrary nonzero polynomials, then
  relation (1) plus relation (2) force b = 0, and with equal leading coefficients B = D. This is the
  k_A = 1 case (stronger than G3's k_A = k_B = 1). Relations (1) and (2) are hypotheses here.

What is NOT in Lean: relation (2) (one coefficient comparison), the elementary coefficient facts, the
existence of the split P = AB, Q = AB̌ in general degree, putting a k = 1 factor in the form
(X − w)^{j+1}Π, G2 (including the a = 0 case and disjointness), G4, G5, G6. **CheckGeneral.lean proves
no new degree and no new class of polynomials on its own**; it is the single-orbit lemma and the column
reduction. The README and PROOF-general.md describe it accurately, except the §7.3 remark noted in §2.

## 5. Formalisation estimate (for a possible follow-up run)

- G3 + G4 in every degree, from `magnitude P = magnitude Q`: (i) the split lemma in general degree
  (multiset of roots per orbit; `Polynomial.roots`, `Multiset.count`, `C_leadingCoeff_mul_prod_multiset_X_sub_C`,
  as in Check.lean's `splitSigns` but for arbitrary n), ~200–300 lines; (ii) coefficient facts and
  relation (2), ~100 lines (`Polynomial.nextCoeff`, `coeff_mul` on monic products, `comp_neg_X`);
  (iii) the net-data bookkeeping: writing A as ∏_τ (X − s_τ)^{c_τ} times a reflection-invariant factor,
  and G2's disjointness and a = 0 case, most naturally as polynomial identities (multiply (1) through
  rather than use rational functions), ~300–500 lines; (iv) G4's counting, ~100 lines. Total roughly
  800–1,200 lines; mathlib has everything needed (`Polynomial.rootMultiplicity`,
  `exists_eq_pow_rootMultiplicity_mul_and_not_dvd`, `IsAlgClosed.splits`, `Finset` cardinalities). The
  hardest part is (iii): G2 is stated with T_A, Ũ_A in t = z², which needs either `Polynomial.expand`
  (substitution z ↦ z²) or a reformulation in z.
- G5 in every degree: the reduction to θ needs (iii) plus the k = 2 shape algebra; the real-rootedness
  argument is the same as `cubicRoots`/`realContra` in Check5.lean, parametrised by d₁ > d₂ ≥ 1
  (`nlinarith`/`polyrith` certificates for the sign facts, intermediate value theorem from
  `intermediate_value_Ioo`). Another 500–800 lines.
- The analytic bridge (BGJ Lemmas 2.1–2.2: Bargmann transform, the uncertainty principle of [BDJ]) is far
  outside current mathlib and should stay on paper.

## 6. Verdict

**PROOF-general.md does not claim Bueckner's conjecture for all degrees, and it does not prove it.** It
proves partial results and states the remaining step as a conjecture (the "second-coefficient
conjecture", §5). The assignment's description of the file as a proof for every degree is inaccurate; the
README and the coordinator's note describe it correctly.

For what it does claim: **correct after small stated repairs; no counterexample.**

- G1, G2, G3, G4, G5: correct. Every identity re-derived and checked symbolically; relation (1) checked
  exactly from the definition in degrees 6–9 on degenerate splits; no hidden genericity (repeated roots,
  zero roots, opposite pairs and multiplicities are handled by the net-data reduction, and the coprimality
  of Ũ_A and T_A holds unconditionally).
- G6.1 (every degree ≤ 5): correct, and on paper it needs neither BGJ Theorem 2.4 nor Lean (every k = 2
  split in degree ≤ 5 has a (1,1) side). Consistent with the Lean proofs in degrees 4 and 5.
- G6.2 (degree 6 reduces to the single pattern (2,1;2,1)): correct as an enumeration, **conditional on BGJ
  Theorem 2.4 (second step) for generic sextics**, which nobody here has re-verified.
- G6.3 (open list in degree 7) and the "at most five squares" statement: correct.

Repairs (none changes a theorem):
1. §4: "the relations are equivalent to three conditions" needs P ≠ 0; add the one-line argument that P = 0
   forces s real, u imaginary and n = Σu² − Σs² < 0 (§2 above).
2. G5: the admissible ranges of x come from both conditions together, not "the first condition"; and D̃ ≠ 0
   uses b ≠ 0 as well as P ≠ 0. Wording only.
3. §7.3 and README: formalising G4 also needs G2's a = 0 case and disjointness of class sets, not only the
   three listed pieces. README's "BGJ's identities (21) and (23) hold without genericity" is true only in the
   net form of G2 (with padding the polynomial identity (21) is not implied); PROOF-general.md itself says it
   correctly.
4. README/§6: "every solution of the reduced two-class system has n < 0" overstates what random Newton starts
   can show, because on the real family (A-roots real, B-roots imaginary) the solutions form curves. My
   direct sweep of those curves (weights ≤ 4) supports the claim; the k = 3 runs are weak (my positive
   control found k = 3 solutions where the run found none).

**What would turn this into a full proof.** Either the second-coefficient conjecture (G1 has no solution
with n > 0 for any net configuration with ab ≠ 0), or the BGJ bivariate second step made to work without
genericity. The first open case is degree 6, pattern (2,1;2,1). My numerics on that pattern (real-family
sweep, isolated non-real solutions n ≈ −1.74 and −0.30, exact full-data search on small Gaussian roots)
find nothing with n > 0, so the second-coefficient route looks viable there; I did not find a proof.

## 7. What I did not check

- Bueckner's original report (not reachable) and the uncertainty-principle input to BGJ Lemma 2.1.
- BGJ Theorem 2.4's second step (used for generic sextics in G6.2); I read it once and did not audit it.
- The Möbius change of variable between G5's θ and Check5.lean's ξ; Check5.lean's internal proofs beyond the
  coordinator's earlier check (I only grepped it for forbidden constructs).
- The run's `.scratch/bueckner-hermite/opus3/` numerical scripts other than reading `reduced3.py`.
- Numerical searches are evidence only: k = 2 non-real solutions with weights > 2, the real families for
  k = 3, and patterns with weights > 4 were not explored by me.
