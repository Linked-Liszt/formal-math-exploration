import Mathlib

/-!
# Angular-exclusion certificate for cubic Laue indexing

Standalone check for `results/laue-angular-exclusion` (claude-opus-5-5, 2026-11-29).

Vocabulary (plain mathlib):
* a vector is `Fin 3 → ℝ`, a rotation is a real 3×3 matrix with `Rᵀ * R = 1` and `det R = 1`;
* the rotation angle `θ` of a rotation `Q` is encoded by its trace, `trace Q = 1 + 2 cos θ`, so
  "`R` is at angle at least `δ` from `g`" is `trace (gᵀ * R) ≤ 1 + 2 cos δ`;
* distances are Euclidean chords, written with squared lengths `sq (u - v) ≤ c ^ 2`; an
  unsigned line match allows either sign of the second vector.

Contents:
1. `disp_sq`, `disp_le_two_sin`: a rotation by angle at most `r` moves every vector `x` by at
   most `2 sin (r/2) ‖x‖` (the covering soundness lemma, in trace form).
2. `score_cover`, `score_cover_angle`: the score with tolerance `c` at `R` is at most the score
   with tolerance `c + 2 sin (r/2)` at any `R₀` within angle `r` of `R`.
3. `certificate`: score above a table value plus the spurious-line budget forces the candidate
   to be within angle `δ` of the excluded set (instances `certificate_cubic`, `certificate_twin`).
4. `twin_companion`: a candidate that matches a line which a relative `Y` cannot match is not
   within angle `η` of `Y`.
5. `matched_index`: the separation condition that makes every matched spot correctly indexed.
6. `axes_instance`: a fully proved table value (`B = 1`) for the list of the three cubic axes.
-/

namespace LaueAngular
open Matrix

abbrev V := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- Proper rotation. -/
structure Proper (R : Mat) : Prop where
  orth : Rᵀ * R = 1
  det : R.det = 1

/-- Squared Euclidean length. -/
def sq (x : V) : ℝ := x ⬝ᵥ x

theorem sq_nonneg' (x : V) : 0 ≤ sq x := by
  unfold sq dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem preserves_dot {R : Mat} (r : Proper R) (x y : V) :
    (R *ᵥ x) ⬝ᵥ (R *ᵥ y) = x ⬝ᵥ y := by
  rw [← dotProduct_transpose_mulVec, mulVec_mulVec, r.orth, one_mulVec]
  exact dotProduct_comm _ _

theorem Proper.mul {R S : Mat} (r : Proper R) (s : Proper S) : Proper (R * S) := by
  constructor
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, r.orth, Matrix.one_mul, s.orth]
  · rw [det_mul, r.det, s.det, one_mul]

theorem Proper.transpose {R : Mat} (r : Proper R) : Proper Rᵀ := by
  constructor
  · rw [transpose_transpose]; exact mul_eq_one_comm.mp r.orth
  · rw [det_transpose, r.det]

/-! ## 1. Displacement by a rotation, in trace form -/

theorem adj_eq_transpose {Q : Mat} (q : Proper Q) : adjugate Q = Qᵀ := by
  have h1 : Q * adjugate Q = 1 := by rw [mul_adjugate, q.det, one_smul]
  calc adjugate Q = (Qᵀ * Q) * adjugate Q := by rw [q.orth, Matrix.one_mul]
    _ = Qᵀ * (Q * adjugate Q) := by rw [Matrix.mul_assoc]
    _ = Qᵀ := by rw [h1, Matrix.mul_one]

/-- Cayley–Hamilton for 3×3 matrices, in adjugate form. -/
theorem cayley3 (Q : Mat) :
    Q * Q = trace Q • Q - trace (adjugate Q) • (1 : Mat) + adjugate Q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjugate_fin_three, trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem sq_rot {Q : Mat} (q : Proper Q) : Q * Q = trace Q • Q - trace Q • (1 : Mat) + Qᵀ := by
  have h := cayley3 Q
  rwa [adj_eq_transpose q, trace_transpose] at h

theorem trace_le_three {Q : Mat} (q : Proper Q) : trace Q ≤ 3 := by
  have col : ∀ i, Q 0 i * Q 0 i + Q 1 i * Q 1 i + Q 2 i * Q 2 i = 1 := by
    intro i
    have e := congrFun (congrFun q.orth i) i
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using e
  have h : ∀ i, Q i i ≤ 1 := by
    intro i
    have := col i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk] at this ⊢ <;>
      nlinarith [mul_self_nonneg (Q 0 0 - 1), mul_self_nonneg (Q 1 1 - 1),
        mul_self_nonneg (Q 2 2 - 1), mul_self_nonneg (Q 1 0), mul_self_nonneg (Q 2 0),
        mul_self_nonneg (Q 0 1), mul_self_nonneg (Q 2 1), mul_self_nonneg (Q 0 2),
        mul_self_nonneg (Q 1 2)]
  rw [trace_fin_three]; linarith [h 0, h 1, h 2]

/-- The symmetric matrix `Q + Qᵀ - (trace Q - 1)` satisfies `K² = (3 - trace Q) K`. -/
theorem K_sq {Q : Mat} (q : Proper Q) :
    let K := Q + Qᵀ - (trace Q - 1) • (1 : Mat)
    K * K = (3 - trace Q) • K := by
  intro K
  have h1 := sq_rot q
  have h2 : Qᵀ * Qᵀ = trace Q • Qᵀ - trace Q • (1 : Mat) + Q := by
    have := congrArg Matrix.transpose h1
    simpa [transpose_mul, transpose_add, transpose_sub, transpose_smul, transpose_one] using this
  have h3 : Q * Qᵀ = 1 := mul_eq_one_comm.mp q.orth
  have h4 : Qᵀ * Q = 1 := q.orth
  simp only [K, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    Matrix.one_mul, Matrix.mul_one, h1, h2, h3, h4]
  module

/-- Covering soundness, trace form: a rotation `Q` moves `x` by at most `√(3 - trace Q) ‖x‖`. -/
theorem disp_sq {Q : Mat} (q : Proper Q) (x : V) :
    sq (Q *ᵥ x - x) ≤ (3 - trace Q) * sq x := by
  set t := trace Q with ht
  let K := Q + Qᵀ - (t - 1) • (1 : Mat)
  have hK : K * K = (3 - t) • K := K_sq q
  have hKt : Kᵀ = K := by
    simp only [K, transpose_add, transpose_sub, transpose_smul, transpose_one, transpose_transpose]
    abel
  -- x ⬝ (K x) in terms of s = x ⬝ (Q x)
  have hw : x ⬝ᵥ (Qᵀ *ᵥ x) = x ⬝ᵥ (Q *ᵥ x) := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  have hKx : x ⬝ᵥ (K *ᵥ x) = 2 * (x ⬝ᵥ (Q *ᵥ x)) - (t - 1) * (x ⬝ᵥ x) := by
    simp only [K, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hw]
    ring
  have hsq : (K *ᵥ x) ⬝ᵥ (K *ᵥ x) = (3 - t) * (x ⬝ᵥ (K *ᵥ x)) := by
    calc (K *ᵥ x) ⬝ᵥ (K *ᵥ x) = (x ᵥ* K) ⬝ᵥ (K *ᵥ x) := by rw [← mulVec_transpose, hKt]
      _ = x ⬝ᵥ (K *ᵥ (K *ᵥ x)) := (dotProduct_mulVec x K (K *ᵥ x)).symm
      _ = x ⬝ᵥ ((K * K) *ᵥ x) := by rw [mulVec_mulVec]
      _ = (3 - t) * (x ⬝ᵥ (K *ᵥ x)) := by rw [hK, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h3 : 0 ≤ 3 - t := by linarith [trace_le_three q]
  have hnn : 0 ≤ x ⬝ᵥ (K *ᵥ x) := by
    by_contra hneg
    push Not at hneg
    have hle : (K *ᵥ x) ⬝ᵥ (K *ᵥ x) ≤ 0 := by rw [hsq]; nlinarith
    have h0 : (K *ᵥ x) ⬝ᵥ (K *ᵥ x) = 0 := le_antisymm hle (sq_nonneg' _)
    rw [dotProduct_self_eq_zero] at h0
    rw [h0, dotProduct_zero] at hneg
    exact lt_irrefl _ hneg
  have hn : sq (Q *ᵥ x - x) = 2 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ (Q *ᵥ x)) := by
    have h1 := preserves_dot q x x
    unfold sq
    simp only [sub_dotProduct, dotProduct_sub]
    rw [h1, dotProduct_comm (Q *ᵥ x) x]
    ring
  rw [hn]
  unfold sq
  nlinarith [hKx, hnn]

/-- Displacement between two rotations. -/
theorem disp_two {R R₀ : Mat} (r : Proper R) (r₀ : Proper R₀) (x : V) :
    sq (R *ᵥ x - R₀ *ᵥ x) ≤ (3 - trace (R₀ᵀ * R)) * sq x := by
  have hQ : Proper (R₀ᵀ * R) := r₀.transpose.mul r
  have h := disp_sq hQ x
  have e : R *ᵥ x - R₀ *ᵥ x = R₀ *ᵥ ((R₀ᵀ * R) *ᵥ x - x) := by
    rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, mul_eq_one_comm.mp r₀.orth,
      Matrix.one_mul]
  have hn : sq (R₀ *ᵥ ((R₀ᵀ * R) *ᵥ x - x)) = sq ((R₀ᵀ * R) *ᵥ x - x) := preserves_dot r₀ _ _
  rw [e, hn]; exact h

/-- Rotation angle at most `r` (trace form) gives displacement at most `2 sin (r/2)`. -/
theorem disp_le_two_sin {R R₀ : Mat} (r : Proper R) (r₀ : Proper R₀) {ρ : ℝ}
    (hang : 1 + 2 * Real.cos ρ ≤ trace (R₀ᵀ * R)) (x : V) :
    sq (R *ᵥ x - R₀ *ᵥ x) ≤ (2 * Real.sin (ρ / 2)) ^ 2 * sq x := by
  have h := disp_two r r₀ x
  have hc : Real.cos ρ = 1 - 2 * Real.sin (ρ / 2) ^ 2 := by
    have h1 := Real.cos_sq (ρ / 2)
    rw [show 2 * (ρ / 2) = ρ by ring] at h1
    have h2 := Real.sin_sq_add_cos_sq (ρ / 2)
    linarith
  have : 3 - trace (R₀ᵀ * R) ≤ (2 * Real.sin (ρ / 2)) ^ 2 := by rw [hc] at hang; nlinarith
  exact h.trans (mul_le_mul_of_nonneg_right this (sq_nonneg' x))

/-! ## 2. Lines, tolerant scores, covering soundness -/

/-- Chord closeness of vectors. -/
def close (c : ℝ) (u v : V) : Prop := sq (u - v) ≤ c ^ 2

/-- Unsigned line match: either sign of the second vector. -/
def lineClose (c : ℝ) (u v : V) : Prop := close c u v ∨ close c u (-v)

theorem cauchy (a b : V) : (a ⬝ᵥ b) ^ 2 ≤ sq a * sq b := by
  simp only [sq, dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
    sq_nonneg (a 1 * b 2 - a 2 * b 1)]

theorem close_trans {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) {u v w : V}
    (h1 : close c u v) (h2 : close d v w) : close (c + d) u w := by
  unfold close at *
  have e : u - w = (u - v) + (v - w) := by abel
  rw [e]
  have cs := cauchy (u - v) (v - w)
  have hab : (u - v) ⬝ᵥ (v - w) ≤ c * d := by
    have : ((u - v) ⬝ᵥ (v - w)) ^ 2 ≤ (c * d) ^ 2 := by
      calc _ ≤ sq (u - v) * sq (v - w) := cs
        _ ≤ c ^ 2 * d ^ 2 := mul_le_mul h1 h2 (sq_nonneg' _) (sq_nonneg _)
        _ = (c * d) ^ 2 := by ring
    nlinarith [mul_nonneg hc hd]
  have : sq ((u - v) + (v - w)) = sq (u - v) + 2 * ((u - v) ⬝ᵥ (v - w)) + sq (v - w) := by
    simp only [sq, add_dotProduct, dotProduct_add, dotProduct_comm (v - w) (u - v)]; ring
  rw [this]; nlinarith

theorem close_symm {c : ℝ} {u v : V} (h : close c u v) : close c v u := by
  unfold close sq at *
  have : v - u = -(u - v) := by abel
  rw [this, neg_dotProduct, dotProduct_neg, neg_neg]; exact h

theorem close_neg {c : ℝ} {u v : V} (h : close c u v) : close c (-u) (-v) := by
  unfold close sq at *
  have : -u - -v = -(u - v) := by abel
  rw [this, neg_dotProduct, dotProduct_neg, neg_neg]; exact h

theorem lineClose_trans {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) {u v w : V}
    (h1 : close c u v) (h2 : lineClose d v w) : lineClose (c + d) u w := by
  rcases h2 with h2 | h2
  · exact Or.inl (close_trans hc hd h1 h2)
  · exact Or.inr (close_trans hc hd h1 h2)

open Classical in
/-- Number of predicted lines `p ∈ P` whose image `R p` is within chord `c` of some line of `T`. -/
noncomputable def score (R : Mat) (c : ℝ) (P T : Finset V) : ℕ :=
  (P.filter (fun p => ∃ q ∈ T, lineClose c (R *ᵥ p) q)).card

/-- Covering soundness for scores: moving every predicted image by at most `d` costs at most `d`
of tolerance. -/
theorem score_cover {R R₀ : Mat} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (P T : Finset V)
    (hmove : ∀ p ∈ P, close d (R₀ *ᵥ p) (R *ᵥ p)) :
    score R c P T ≤ score R₀ (d + c) P T := by
  classical
  unfold score
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  obtain ⟨hpP, q, hq, hcl⟩ := hp
  exact ⟨hpP, q, hq, lineClose_trans hd hc (hmove p hpP) hcl⟩

/-- Covering soundness with the rotation angle: for unit predicted vectors, every `R` within
angle `ρ` of `R₀` satisfies `S_c(R) ≤ S_{c + 2 sin (ρ/2)}(R₀)`. -/
theorem score_cover_angle {R R₀ : Mat} (r : Proper R) (r₀ : Proper R₀) {c ρ : ℝ}
    (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (hρπ : ρ ≤ 2 * Real.pi) (P T : Finset V)
    (unit : ∀ p ∈ P, sq p = 1) (hang : 1 + 2 * Real.cos ρ ≤ trace (R₀ᵀ * R)) :
    score R c P T ≤ score R₀ (2 * Real.sin (ρ / 2) + c) P T := by
  have hs : 0 ≤ 2 * Real.sin (ρ / 2) := by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := ρ / 2) (by linarith) (by linarith)
    linarith
  apply score_cover hc hs
  intro p hp
  have h := disp_le_two_sin r r₀ hang p
  rw [unit p hp, mul_one] at h
  exact close_symm h

/-! ## 3. The certificate -/

/-- `R` is at rotation angle at least `δ` from every element of `S`. -/
def Far (S : Set Mat) (δ : ℝ) (R : Mat) : Prop := ∀ g ∈ S, trace (gᵀ * R) ≤ 1 + 2 * Real.cos δ

theorem lineClose_rot {R : Mat} (r : Proper R) {c : ℝ} {u v : V} :
    lineClose c (R *ᵥ u) (R *ᵥ v) ↔ lineClose c u v := by
  have key : ∀ w z : V, sq (R *ᵥ w - R *ᵥ z) = sq (w - z) := by
    intro w z; rw [← mulVec_sub]; exact preserves_dot r _ _
  unfold lineClose close
  rw [← mulVec_neg, key, key]

open Classical in
/-- **Certificate (i)/(ii).** Hypotheses: a table value `B` bounding the exact-observation score with
tolerance `c + κ` for every rotation at angle at least `δ` from `S`; observed lines are either
within chord `κ` of a true line or belong to a set `E` of at most `b` spurious lines; predicted
lines are pairwise farther apart than `2c` (so one observed line explains at most one prediction).
Conclusion: a candidate scoring more than `B + b` against the observations is within angle `δ`
of some element of `S`. -/
theorem certificate (S : Set Mat) (δ c κ : ℝ) (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (P T Y E : Finset V) (B b : ℕ)
    (tab : ∀ Q, Proper Q → Far S δ Q → score Q (c + κ) P T ≤ B)
    (cover : ∀ y ∈ Y, y ∈ E ∨ ∃ q ∈ T, lineClose κ y q)
    (budget : E.card ≤ b)
    (sepP : ∀ p ∈ P, ∀ p' ∈ P, lineClose (c + c) p p' → p = p')
    {R : Mat} (r : Proper R) (pass : B + b < score R c P Y) : ¬ Far S δ R := by
  intro far
  have hT := tab R r far
  let good := P.filter (fun p => ∃ q ∈ T, lineClose (c + κ) (R *ᵥ p) q)
  let bad := P.filter (fun p => ∃ y ∈ E, lineClose c (R *ᵥ p) y)
  have hsplit : P.filter (fun p => ∃ y ∈ Y, lineClose c (R *ᵥ p) y) ⊆ good ∪ bad := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨hpP, y, hy, hcl⟩ := hp
    rcases cover y hy with he | ⟨q, hq, hyq⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpP, y, he, hcl⟩)
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨hpP, q, hq, ?_⟩
      rcases hcl with h | h
      · exact lineClose_trans hc hκ h hyq
      · have h' : close c (R *ᵥ p) (-y) := h
        rcases hyq with h2 | h2
        · exact Or.inr (close_trans hc hκ h' (close_neg h2))
        · have h3 := close_neg h2
          rw [neg_neg] at h3
          exact Or.inl (close_trans hc hκ h' h3)
  -- each spurious line explains at most one prediction
  have hbad : bad.card ≤ E.card := by
    have hpick : ∀ p ∈ bad, ∃ y ∈ E, lineClose c (R *ᵥ p) y := fun p hp =>
      (Finset.mem_filter.mp hp).2
    choose! f hfE hfc using hpick
    apply Finset.card_le_card_of_injOn f
    · intro p hp; exact hfE p (Finset.mem_coe.mp hp)
    · intro p hp p' hp' hpp
      have hp1 : p ∈ bad := Finset.mem_coe.mp hp
      have hp2 : p' ∈ bad := Finset.mem_coe.mp hp'
      have hpP := (Finset.mem_filter.mp hp1).1
      have hpP' := (Finset.mem_filter.mp hp2).1
      apply sepP p hpP p' hpP'
      have h1 := hfc p hp1
      have h2 := hfc p' hp2
      rw [hpp] at h1
      rw [← lineClose_rot r]
      -- both images are within c of the same line f p'
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact Or.inl (close_trans hc hc h1 (close_symm h2))
      · -- R p near y, R p' near -y
        have h3 := close_neg (close_symm h2)
        rw [neg_neg] at h3
        exact Or.inr (close_trans hc hc h1 h3)
      · have := close_trans hc hc h1 (close_neg (close_symm h2))
        exact Or.inr this
      · exact Or.inl (close_trans hc hc h1 (close_symm h2))
  have hle : score R c P Y ≤ score R (c + κ) P T + E.card := by
    unfold score
    calc _ ≤ (good ∪ bad).card := Finset.card_le_card hsplit
      _ ≤ good.card + bad.card := Finset.card_union_le _ _
      _ ≤ _ := by simp only [good]; exact Nat.add_le_add_left hbad _
  omega

/-- Cubic rotations: proper with all entries in `{0, 1, -1}`. -/
def Cubic : Set Mat := {g | Proper g ∧ ∀ i j, g i j = 0 ∨ g i j = 1 ∨ g i j = -1}

/-- Rotations of coincidence index three (the 96 Σ3 twin relatives): proper, `3 g` integral,
not cubic. -/
def Twin : Set Mat := {g | Proper g ∧ (∀ i j, ∃ z : ℤ, 3 * g i j = z) ∧ g ∉ Cubic}

/-- Theorem (i): passing `B + b` certifies the orientation within `δ` up to cubic symmetry. -/
theorem certificate_cubic (δ c κ : ℝ) (hc : 0 ≤ c) (hκ : 0 ≤ κ) (P T Y E : Finset V) (B b : ℕ)
    (tab : ∀ Q, Proper Q → Far Cubic δ Q → score Q (c + κ) P T ≤ B)
    (cover : ∀ y ∈ Y, y ∈ E ∨ ∃ q ∈ T, lineClose κ y q) (budget : E.card ≤ b)
    (sepP : ∀ p ∈ P, ∀ p' ∈ P, lineClose (c + c) p p' → p = p')
    {R : Mat} (r : Proper R) (pass : B + b < score R c P Y) :
    ∃ g ∈ Cubic, 1 + 2 * Real.cos δ < trace (gᵀ * R) := by
  have h := certificate Cubic δ c κ hc hκ P T Y E B b tab cover budget sepP r pass
  unfold Far at h; push Not at h; exact h

/-- Theorem (ii): passing `U + b` certifies the orientation within `δ` of a cubic symmetry or of a
Σ3 twin relative. -/
theorem certificate_twin (δ c κ : ℝ) (hc : 0 ≤ c) (hκ : 0 ≤ κ) (P T Y E : Finset V) (U b : ℕ)
    (tab : ∀ Q, Proper Q → Far (Cubic ∪ Twin) δ Q → score Q (c + κ) P T ≤ U)
    (cover : ∀ y ∈ Y, y ∈ E ∨ ∃ q ∈ T, lineClose κ y q) (budget : E.card ≤ b)
    (sepP : ∀ p ∈ P, ∀ p' ∈ P, lineClose (c + c) p p' → p = p')
    {R : Mat} (r : Proper R) (pass : U + b < score R c P Y) :
    ∃ g ∈ Cubic ∪ Twin, 1 + 2 * Real.cos δ < trace (gᵀ * R) := by
  have h := certificate (Cubic ∪ Twin) δ c κ hc hκ P T Y E U b tab cover budget sepP r pass
  unfold Far at h; push Not at h; exact h

/-! ## 4. Companion twin test -/

/-- If `R` is within angle `η` of `Y` and matches the prediction `p` within `c` to a true line, then
`Y p` is within `c + 2 sin (η/2)` of a true line. Contrapositive: a matched prediction whose image
under `Y` is far from every true line rules out `Y` (and its `η`-neighbourhood). -/
theorem twin_companion {R Y : Mat} (r : Proper R) (y : Proper Y) {c η : ℝ} (hc : 0 ≤ c)
    (hη : 0 ≤ η) (hηπ : η ≤ 2 * Real.pi) (T : Finset V) {p : V} (hp : sq p = 1)
    (hang : 1 + 2 * Real.cos η ≤ trace (Yᵀ * R)) (hm : ∃ q ∈ T, lineClose c (R *ᵥ p) q) :
    ∃ q ∈ T, lineClose (2 * Real.sin (η / 2) + c) (Y *ᵥ p) q := by
  obtain ⟨q, hq, hcl⟩ := hm
  have hs : 0 ≤ 2 * Real.sin (η / 2) := by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := η / 2) (by linarith) (by linarith)
    linarith
  have h := disp_le_two_sin r y hang p
  rw [hp, mul_one] at h
  exact ⟨q, hq, lineClose_trans hs hc (close_symm h) hcl⟩

/-! ## 5. Separation: correct indexing of matched spots -/

/-- If the candidate is within angle `δ` of the symmetry `g`, a matched spot `q` (a true line within
chord `c` of the prediction `R p`) is the line of `g p`, provided no other true line lies within
chord `2 sin (δ/2) + c` of `g p`. With `σ` the least angle between a line of `D_M` and a different
line of `D_{M'}`, the hypothesis `hsep` holds whenever `2 sin (δ/2) + c < 2 sin (σ/2)`. -/
theorem matched_index {R g : Mat} (r : Proper R) (hg : Proper g) {c δ : ℝ} (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) (hδπ : δ ≤ 2 * Real.pi) (T : Finset V) {p q : V} (hp : sq p = 1)
    (hang : 1 + 2 * Real.cos δ ≤ trace (gᵀ * R)) (hq : q ∈ T) (hm : lineClose c (R *ᵥ p) q)
    (hsep : ∀ q' ∈ T, lineClose (2 * Real.sin (δ / 2) + c) (g *ᵥ p) q' →
      q' = g *ᵥ p ∨ q' = -(g *ᵥ p)) :
    q = g *ᵥ p ∨ q = -(g *ᵥ p) := by
  have hs : 0 ≤ 2 * Real.sin (δ / 2) := by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := δ / 2) (by linarith) (by linarith)
    linarith
  have h := disp_le_two_sin r hg hang p
  rw [hp, mul_one] at h
  exact hsep q hq (lineClose_trans hs hc (close_symm h) hm)

/-! ## 6. A fully proved instance: the three cubic axes

Predicted and true lists are both `{e₀, e₁, e₂}` (the P list with `M = M' = 1`). Any rotation
that matches two of the axes within chord `c` is within trace distance `3c²` of a cubic rotation,
so the table value is `B ≤ 1` whenever `1 + 2 cos δ < 3 - 3c²`, i.e. `4 sin²(δ/2) > 3c²`. -/

/-- Standard basis vector. -/
def ax (i : Fin 3) : V := Pi.single i 1

/-- Signed standard basis vector. -/
def sax (s : Bool) (j : Fin 3) : V := if s then -(ax j) else ax j

theorem mulVec_ax (A : Mat) (i : Fin 3) : A *ᵥ ax i = fun k => A k i := by
  ext k; simp [ax, mulVec, dotProduct, Pi.single_apply]

theorem dot_ax (x : V) (j : Fin 3) : x ⬝ᵥ ax j = x j := by
  simp [ax, dotProduct, Pi.single_apply]

theorem dot_sax (x : V) (s : Bool) (j : Fin 3) : x ⬝ᵥ sax s j = (if s then -1 else 1) * x j := by
  cases s <;> simp [sax, dot_ax, dotProduct_neg]

theorem sq_sax (s : Bool) (j : Fin 3) : sq (sax s j) = 1 := by
  cases s <;> simp [sq, sax, dot_ax, ax, Pi.single_apply]

theorem sq_sub_units {u t : V} (hu : sq u = 1) (ht : sq t = 1) : sq (u - t) = 2 - 2 * (u ⬝ᵥ t) := by
  unfold sq at *
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm t u]
  linarith

theorem sq_Rax {R : Mat} (r : Proper R) (i : Fin 3) : sq (R *ᵥ ax i) = 1 := by
  unfold sq; rw [preserves_dot r]; exact sq_sax false i

/-- One near-match of an axis to a signed axis pins one matrix entry. -/
theorem entry_of_close {R : Mat} (r : Proper R) {c : ℝ} {i j : Fin 3} {s : Bool}
    (h : close c (R *ᵥ ax i) (sax s j)) : 2 - 2 * ((if s then -1 else 1) * R j i) ≤ c ^ 2 := by
  have e := sq_sub_units (sq_Rax r i) (sq_sax s j)
  unfold close at h
  rw [e, dot_sax] at h
  have hR : (R *ᵥ ax i) j = R j i := by rw [mulVec_ax]
  rw [hR] at h; exact h

-- Signed permutation matrices, as in the two-cutoff check.
def perm : Fin 6 → (Fin 3 → Fin 3) :=
  ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]
def coord (p : Fin 6) (b : Fin 8) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => if perm p i = j then (if b.val.testBit i.val then -1 else 1) else 0
def zsax (s : Bool) (j : Fin 3) : Fin 3 → ℤ := fun l => if l = j then (if s then -1 else 1) else 0

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem coord_props : ∀ p b, (∀ i j, ((coord p b)ᵀ * coord p b) i j =
    (1 : Matrix (Fin 3) (Fin 3) ℤ) i j) ∧
    ∀ i j, coord p b i j = 0 ∨ coord p b i j = 1 ∨ coord p b i j = -1 := by
  intro p b
  constructor
  · revert p b; decide +kernel
  · revert p b; decide +kernel

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- Any assignment of two distinct axes to two distinct signed axes extends to a proper signed
permutation (columns `i ↦ s e_j`, `i' ↦ s' e_j'`). -/
private theorem extend_pair : ∀ i i' j j' : Fin 3, ∀ s s' : Bool, i ≠ i' → j ≠ j' →
    ∃ p b, (coord p b).det = 1 ∧ (∀ k, coord p b k i = zsax s j k) ∧
      (∀ k, coord p b k i' = zsax s' j' k) := by
  decide +kernel

private theorem cubic_of_coord (p : Fin 6) (b : Fin 8) (hdet : (coord p b).det = 1) :
    (coord p b).map (Int.castRingHom ℝ) ∈ Cubic := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change ((coord p b).map _)ᵀ * (coord p b).map _ = 1
    rw [← Matrix.transpose_map, ← Matrix.map_mul]
    have orth : (coord p b)ᵀ * coord p b = 1 := Matrix.ext (coord_props p b).1
    simp [orth]
  · change ((Int.castRingHom ℝ).mapMatrix (coord p b)).det = 1
    rw [← RingHom.map_det, hdet]; simp
  · intro i j
    rcases (coord_props p b).2 i j with h | h | h <;> simp [h]

/-- An elementary inequality behind the trace bound. -/
theorem tr_aux {a b x y k c : ℝ} (hc2 : c ^ 2 ≤ 1) (ha : 2 - 2 * a ≤ c ^ 2)
    (hb : 2 - 2 * b ≤ c ^ 2) (hx : x ^ 2 ≤ c ^ 2) (hy : y ^ 2 ≤ c ^ 2) (hk : k = a * b - x * y) :
    3 - 3 * c ^ 2 ≤ a + b + k := by
  subst hk
  have hu : 0 ≤ 1 - c ^ 2 / 2 := by nlinarith
  have ha' : 0 ≤ a - (1 - c ^ 2 / 2) := by linarith
  have hb' : 0 ≤ b - (1 - c ^ 2 / 2) := by linarith
  have hxy : x * y ≤ c ^ 2 := by nlinarith [sq_nonneg (x - y)]
  nlinarith [mul_nonneg ha' hb', mul_nonneg hu ha', mul_nonneg hu hb', sq_nonneg (c ^ 2)]

/-- Off-diagonal entries are bounded by the displacement of the column. -/
theorem offdiag {Q : Mat} {k i : Fin 3} (hki : k ≠ i) :
    Q k i ^ 2 ≤ sq (Q *ᵥ ax i - ax i) := by
  have hk : (Q *ᵥ ax i - ax i) k = Q k i := by
    rw [Pi.sub_apply, mulVec_ax]; simp [ax, Pi.single_apply, hki]
  calc Q k i ^ 2 = (Q *ᵥ ax i - ax i) k * (Q *ᵥ ax i - ax i) k := by rw [hk]; ring
    _ ≤ ∑ l, (Q *ᵥ ax i - ax i) l * (Q *ᵥ ax i - ax i) l :=
        Finset.single_le_sum (f := fun l => (Q *ᵥ ax i - ax i) l * (Q *ᵥ ax i - ax i) l)
          (fun l _ => mul_self_nonneg _) (Finset.mem_univ k)
    _ = sq (Q *ᵥ ax i - ax i) := rfl

/-- The third diagonal entry of a rotation is the complementary principal minor. -/
theorem third {Q : Mat} (q : Proper Q) {i i' : Fin 3} (hii : i ≠ i') :
    ∃ k, trace Q = Q i i + Q i' i' + Q k k ∧ Q k k = Q i i * Q i' i' - Q i i' * Q i' i := by
  have adj := adj_eq_transpose q
  have cof : ∀ k l, adjugate Q k l = Q l k := fun k l => by rw [adj]; rfl
  have c00 := cof 0 0; have c11 := cof 1 1; have c22 := cof 2 2
  simp [adjugate_fin_three] at c00 c11 c22
  rw [trace_fin_three]
  fin_cases i <;> fin_cases i'
  all_goals (try exact absurd rfl hii)
  all_goals (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk] at *)
  · exact ⟨2, by ring, by linear_combination -c22⟩
  · exact ⟨1, by ring, by linear_combination -c11⟩
  · exact ⟨2, by ring, by linear_combination -c22⟩
  · exact ⟨0, by ring, by linear_combination -c00⟩
  · exact ⟨1, by ring, by linear_combination -c11⟩
  · exact ⟨0, by ring, by linear_combination -c00⟩

/-- Trace bound from two nearly fixed axes. -/
theorem trace_of_two {Q : Mat} (q : Proper Q) {c : ℝ} (hc2 : c ^ 2 ≤ 1) {i i' : Fin 3}
    (hii : i ≠ i') (h1 : sq (Q *ᵥ ax i - ax i) ≤ c ^ 2) (h2 : sq (Q *ᵥ ax i' - ax i') ≤ c ^ 2) :
    3 - 3 * c ^ 2 ≤ trace Q := by
  have d1 : 2 - 2 * Q i i ≤ c ^ 2 := by
    have := entry_of_close q (c := c) (s := false) (j := i) (by unfold close; simpa [sax] using h1)
    simpa using this
  have d2 : 2 - 2 * Q i' i' ≤ c ^ 2 := by
    have := entry_of_close q (c := c) (s := false) (j := i') (by unfold close; simpa [sax] using h2)
    simpa using this
  have o1 : Q i' i ^ 2 ≤ c ^ 2 := (offdiag (Q := Q) (Ne.symm hii)).trans h1
  have o2 : Q i i' ^ 2 ≤ c ^ 2 := (offdiag (Q := Q) hii).trans h2
  obtain ⟨k, ht, hk⟩ := third q hii
  rw [ht]
  exact tr_aux hc2 d1 d2 o2 o1 hk

theorem lineClose_sax {c : ℝ} {u : V} {j : Fin 3} (h : lineClose c u (ax j)) :
    ∃ s, close c u (sax s j) := by
  rcases h with h | h
  · exact ⟨false, by simpa [sax] using h⟩
  · exact ⟨true, by simpa [sax] using h⟩

/-- Two matched axes force a nearby cubic rotation. -/
theorem axes_instance {R : Mat} (r : Proper R) {c : ℝ} (hc2 : c ^ 2 < 1 / 2)
    {i i' j j' : Fin 3} (hii : i ≠ i')
    (h1 : lineClose c (R *ᵥ ax i) (ax j)) (h2 : lineClose c (R *ᵥ ax i') (ax j')) :
    ∃ G ∈ Cubic, 3 - 3 * c ^ 2 ≤ trace (Gᵀ * R) := by
  obtain ⟨s, hs⟩ := lineClose_sax h1
  obtain ⟨s', hs'⟩ := lineClose_sax h2
  have e1 := entry_of_close r hs
  have e2 := entry_of_close r hs'
  -- the two targets are distinct axes
  have hjj : j ≠ j' := by
    intro hj; subst hj
    have row : ∑ l, R j l ^ 2 = 1 := by
      have hRRt : R * Rᵀ = 1 := mul_eq_one_comm.mp r.orth
      have e := congrFun (congrFun hRRt j) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at e
      rw [← e]; exact Finset.sum_congr rfl fun l _ => by ring
    have hu : 3 / 4 < 1 - c ^ 2 / 2 := by linarith
    have q1 : (1 - c ^ 2 / 2) ^ 2 ≤ R j i ^ 2 := by
      cases s <;> simp at e1 <;> nlinarith
    have q2 : (1 - c ^ 2 / 2) ^ 2 ≤ R j i' ^ 2 := by
      cases s' <;> simp at e2 <;> nlinarith
    have hsum : R j i ^ 2 + R j i' ^ 2 ≤ 1 := by
      rw [← row]
      calc R j i ^ 2 + R j i' ^ 2 = ∑ l ∈ {i, i'}, R j l ^ 2 :=
            (Finset.sum_pair (f := fun l => R j l ^ 2) hii).symm
        _ ≤ ∑ l, R j l ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _ => sq_nonneg _)
    have hu2 : (3 / 4 : ℝ) ^ 2 < (1 - c ^ 2 / 2) ^ 2 := by nlinarith
    nlinarith
  obtain ⟨p, b, hdet, he1, he2⟩ := extend_pair i i' j j' s s' hii hjj
  let G := (coord p b).map (Int.castRingHom ℝ)
  have hG : G ∈ Cubic := cubic_of_coord p b hdet
  refine ⟨G, hG, ?_⟩
  have gp : Proper G := hG.1
  have hQ : Proper (Gᵀ * R) := gp.transpose.mul r
  have gcol : ∀ (k : Fin 3) (j₀ : Fin 3) (t : Bool), (∀ l, coord p b l k = zsax t j₀ l) →
      G *ᵥ ax k = sax t j₀ := by
    intro k j₀ t hk
    rw [mulVec_ax]; ext l
    simp only [G, Matrix.map_apply, Int.coe_castRingHom, hk l, zsax]
    cases t <;> by_cases hl : l = j₀ <;> simp [sax, ax, hl, Pi.single_apply]
  have key : ∀ (k j₀ : Fin 3) (t : Bool), G *ᵥ ax k = sax t j₀ →
      close c (R *ᵥ ax k) (sax t j₀) → sq ((Gᵀ * R) *ᵥ ax k - ax k) ≤ c ^ 2 := by
    intro k j₀ t hk hcl
    have e : (Gᵀ * R) *ᵥ ax k - ax k = Gᵀ *ᵥ (R *ᵥ ax k - G *ᵥ ax k) := by
      rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, gp.orth, one_mulVec]
    rw [e]
    have := preserves_dot gp.transpose (R *ᵥ ax k - G *ᵥ ax k) (R *ᵥ ax k - G *ᵥ ax k)
    unfold sq; rw [this, hk]; exact hcl
  exact trace_of_two hQ (by nlinarith [sq_nonneg c]) hii
    (key i j s (gcol i j s he1) hs) (key i' j' s' (gcol i' j' s' he2) hs')

/-- The axes list. -/
noncomputable def axes : Finset V := {ax 0, ax 1, ax 2}

/-- **Fully proved table value.** For the three axes, every rotation at angle at least `δ` from all
cubic rotations scores at most one, provided `1 + 2 cos δ < 3 - 3c²` and `c² < 1/2`. -/
theorem axes_table {R : Mat} (r : Proper R) {c δ : ℝ} (hc2 : c ^ 2 < 1 / 2)
    (hδ : 1 + 2 * Real.cos δ < 3 - 3 * c ^ 2) (far : Far Cubic δ R) :
    score R c axes axes ≤ 1 := by
  classical
  unfold score
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcon
  simp only [Finset.mem_filter] at hx hy
  obtain ⟨hxA, qx, hqx, hcx⟩ := hx
  obtain ⟨hyA, qy, hqy, hcy⟩ := hy
  have mem : ∀ z ∈ axes, ∃ k, z = ax k := by
    intro z hz
    simp only [axes, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  obtain ⟨i, rfl⟩ := mem x hxA
  obtain ⟨i', rfl⟩ := mem y hyA
  obtain ⟨j, rfl⟩ := mem qx hqx
  obtain ⟨j', rfl⟩ := mem qy hqy
  have hii : i ≠ i' := fun h => hxy (by rw [h])
  obtain ⟨G, hG, htr⟩ := axes_instance r hc2 hii hcx hcy
  have := far G hG
  linarith

end LaueAngular

#print axioms LaueAngular.axes_table
#print axioms LaueAngular.axes_instance
#print axioms LaueAngular.K_sq
#print axioms LaueAngular.disp_sq
#print axioms LaueAngular.disp_le_two_sin
#print axioms LaueAngular.score_cover
#print axioms LaueAngular.score_cover_angle
#print axioms LaueAngular.certificate
#print axioms LaueAngular.certificate_cubic
#print axioms LaueAngular.certificate_twin
#print axioms LaueAngular.twin_companion
#print axioms LaueAngular.matched_index
