import XrayMath.Rounding.Statement

/-!
# The two-pixel decoder: exactness, uniqueness, noise tolerance, and the 1/6 limit

Generic over an ordered field with a floor function (so it applies to `ℝ` and, computably, to `ℚ`).
-/

namespace XrayMath.Rounding

open Finset

set_option linter.unusedSectionVars false

variable {ι K : Type*} {n : ℕ}

section Generic

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- `earlier` only sees the coefficients before `i`. -/
theorem earlier_congr (g : Fin n → ι → ℤ) {c c' : Fin n → K} (i : Fin n) (h : ∀ j, j < i → c j = c' j)
    (z : ι) : earlier g c i z = earlier g c' i z := by
  unfold earlier
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rw [h j hj]
  · rfl

/-- What is left of the data at a pixel that no later vector touches. -/
theorem synth_sub_earlier (g : Fin n → ι → ℤ) (x : ι → ℤ) (a : Fin n → K) (i : Fin n) (z : ι)
    (hz : ∀ j, i < j → g j z = 0) :
    synth g x a z - earlier g a i z = (x z : K) + a i * (g i z : K) := by
  unfold synth earlier
  have : ∑ j, a j * (g j z : K) - ∑ j, (if j < i then a j * (g j z : K) else 0) =
      ∑ j, (if j < i then 0 else a j * (g j z : K)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [add_sub_assoc, this, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    split_ifs with hlt
    · rfl
    · have : i < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hji)
      simp [hz j this]
  · simp

/-- The bit at the double pixel is the parity of `x_q - m s x_p`. -/
theorem parity_bit (xp xq s m : ℤ) (hp : xp = 0 ∨ xp = 1) (hq : xq = 0 ∨ xq = 1) (hs : s = 1 ∨ s = -1)
    (hm : m = 2 ∨ m = -2) : (xq - m * s * xp) % 2 = xq := by
  rcases hs with rfl | rfl <;> rcases hm with rfl | rfl <;> rcases hp with rfl | rfl <;>
    rcases hq with rfl | rfl <;> decide

/-- The algebra of one step: from `P = x_p + a s` and `Q = x_q + a m`, the step returns `a` (plus the error at `Q`,
divided by `m`, when `Q` carries an error `eq` and `Q - m s P` still rounds to `x_q - m s x_p`). -/
theorem step_algebra (xp xq s m : ℤ) (hp : xp = 0 ∨ xp = 1) (hq : xq = 0 ∨ xq = 1) (hs : s = 1 ∨ s = -1)
    (hm : m = 2 ∨ m = -2) (a P Q eq : K) (hQ : Q = (xq : K) + a * m + eq)
    (hround : round (Q - ((m * s : ℤ) : K) * P) = xq - m * s * xp) :
    (Q - ((round (Q - ((m * s : ℤ) : K) * P) % 2 : ℤ) : K)) / (m : K) = a + eq / m := by
  rw [hround, parity_bit xp xq s m hp hq hs hm, hQ]
  have hm0 : (m : K) ≠ 0 := by rcases hm with rfl | rfl <;> norm_num
  field_simp
  ring

/-- One exact step. -/
theorem step_exact {g : Fin n → ι → ℤ} {p q : Fin n → ι} (h : TwoPixel g p q) {x : ι → ℤ} (hx : IsBinary x)
    (a c : Fin n → K) (i : Fin n) (hc : ∀ j, j < i → c j = a j) :
    stepCoeff g p q (synth g x a) c i = a i := by
  have hP := synth_sub_earlier g x a i (p i) (h.p_later i)
  have hQ := synth_sub_earlier g x a i (q i) (h.q_later i)
  rw [← earlier_congr g i hc] at hP hQ
  have hs := h.unit i
  have hm := h.double i
  unfold stepCoeff
  simp only []
  rw [hP, hQ]
  have hr : round ((x (q i) : K) + a i * (g i (q i) : K) - ((g i (q i) * g i (p i) : ℤ) : K) *
      ((x (p i) : K) + a i * (g i (p i) : K))) = x (q i) - g i (q i) * g i (p i) * x (p i) := by
    rw [← round_intCast (α := K) (x (q i) - g i (q i) * g i (p i) * x (p i))]
    congr 1
    rcases hs with hs | hs <;> rw [hs] <;> push_cast <;> ring
  have := step_algebra (x (p i)) (x (q i)) (g i (p i)) (g i (q i)) (hx _) (hx _) hs hm (a i)
    ((x (p i) : K) + a i * (g i (p i) : K)) ((x (q i) : K) + a i * (g i (q i) : K)) 0 (by ring) hr
  rw [this]; simp

/-- The decoder recovers the coefficients from exact data. -/
theorem decodeCoeffs_exact {g : Fin n → ι → ℤ} {p q : Fin n → ι} (h : TwoPixel g p q) {x : ι → ℤ}
    (hx : IsBinary x) (a : Fin n → K) : decodeCoeffs g p q (synth g x a) = a := by
  have claim : ∀ k, ∀ j : Fin n, j.val < k → coeffsUpTo g p q (synth g x a) k j = a j := by
    intro k
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · simp only [coeffsUpTo, hlt, ite_true]; exact ih j hlt
      · simp only [coeffsUpTo, heq, lt_irrefl, ite_false, ite_true]
        refine step_exact h hx a _ j fun j' hj' => ih j' ?_
        rw [← heq]; exact hj'
  funext j
  exact claim n j j.isLt

/-- The decoder recovers the image from exact data. -/
theorem decodeImage_exact {g : Fin n → ι → ℤ} {p q : Fin n → ι} (h : TwoPixel g p q) {x : ι → ℤ}
    (hx : IsBinary x) (a : Fin n → K) : decodeImage g p q (synth g x a) = x := by
  funext z
  unfold decodeImage
  rw [decodeCoeffs_exact h hx a]
  unfold synth
  simp

/-- Uniqueness of the decomposition, as a corollary of exact decoding. -/
theorem unique_decomposition {g : Fin n → ι → ℤ} {p q : Fin n → ι} (h : TwoPixel g p q) {x x' : ι → ℤ}
    (hx : IsBinary x) (hx' : IsBinary x') (a a' : Fin n → K) (hy : synth g x a = synth g x' a') :
    a = a' ∧ x = x' := by
  constructor
  · rw [← decodeCoeffs_exact h hx a, ← decodeCoeffs_exact h hx' a', hy]
  · rw [← decodeImage_exact h hx a, ← decodeImage_exact (K := K) h hx' a', hy]

/-! ### Noise -/

/-- One noisy step, with a private double pixel. -/
theorem step_noisy {g : Fin n → ι → ℤ} {p q : Fin n → ι} (h : TwoPixel g p q)
    (hq : ∀ i j, j ≠ i → g j (q i) = 0) {x : ι → ℤ} (hx : IsBinary x) (a c : Fin n → K) (e : ι → K) (ε : K)
    (he : ∀ z, |e z| ≤ ε) (i : Fin n)
    (hε : (6 + 2 * ∑ j, if j < i then |(g j (p i) : K)| else 0) * ε < 1)
    (hc : ∀ j, j < i → |c j - a j| ≤ ε / 2) :
    |stepCoeff g p q (fun z => synth g x a z + e z) c i - a i| ≤ ε / 2 := by
  have hs := h.unit i
  have hm := h.double i
  set s := g i (p i) with hs_def
  set m := g i (q i) with hm_def
  -- the data at q i
  have hQ : (synth g x a (q i) + e (q i)) - earlier g c i (q i) = (x (q i) : K) + a i * m + e (q i) := by
    have h1 : earlier g c i (q i) = 0 := by
      unfold earlier
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hj
      · rw [hq i j (ne_of_lt hj)]; simp
      · rfl
    have h2 := synth_sub_earlier g x a i (q i) (h.q_later i)
    have h3 : earlier g a i (q i) = 0 := by
      unfold earlier
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hj
      · rw [hq i j (ne_of_lt hj)]; simp
      · rfl
    rw [h1]; rw [h3] at h2; rw [← hm_def] at h2; linear_combination h2
  -- the data at p i
  set Ep := earlier g c i (p i) - earlier g a i (p i) with hEp
  have hP : (synth g x a (p i) + e (p i)) - earlier g c i (p i) = (x (p i) : K) + a i * s + (e (p i) - Ep) := by
    have h2 := synth_sub_earlier g x a i (p i) (h.p_later i)
    rw [← hs_def] at h2; linear_combination h2
  have hEp_le : |Ep| ≤ ε / 2 * ∑ j, if j < i then |(g j (p i) : K)| else 0 := by
    have : Ep = ∑ j, if j < i then (c j - a j) * (g j (p i) : K) else 0 := by
      rw [hEp]; unfold earlier; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [this, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs with hj
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hc j hj) (abs_nonneg _)
    · simp
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (he (p i))
  set C := ∑ j, if j < i then |(g j (p i) : K)| else 0 with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ => by split_ifs <;> simp
  -- the rounding is exact
  have hr : round (((x (q i) : K) + a i * m + e (q i)) - ((m * s : ℤ) : K) *
      ((x (p i) : K) + a i * s + (e (p i) - Ep))) = x (q i) - m * s * x (p i) := by
    rw [round_eq_iff]
    have hss : (s : K) * s = 1 := by rcases hs with hs | hs <;> rw [hs] <;> norm_num
    have hval : ((x (q i) : K) + a i * m + e (q i)) - ((m * s : ℤ) : K) * ((x (p i) : K) + a i * s + (e (p i) - Ep))
        = ((x (q i) - m * s * x (p i) : ℤ) : K) + (e (q i) - (m * s : K) * (e (p i) - Ep)) := by
      push_cast; linear_combination (-(a i * (m : K))) * hss
    rw [hval]
    have hms : |((m : K) * s)| = 2 := by
      rcases hs with hs | hs <;> rcases hm with hm | hm <;> rw [hs, hm] <;> norm_num
    have herr : |e (q i) - (m * s : K) * (e (p i) - Ep)| ≤ ε + 2 * (ε + ε / 2 * C) := by
      calc |e (q i) - (m * s : K) * (e (p i) - Ep)| ≤ |e (q i)| + |(m * s : K) * (e (p i) - Ep)| :=
            abs_sub _ _
        _ = |e (q i)| + 2 * |e (p i) - Ep| := by rw [abs_mul, hms]
        _ ≤ ε + 2 * (|e (p i)| + |Ep|) := by
            gcongr
            · exact he _
            · exact abs_sub _ _
        _ ≤ ε + 2 * (ε + ε / 2 * C) := by gcongr; exact he _
    have hlt : ε + 2 * (ε + ε / 2 * C) < 1 / 2 := by nlinarith
    constructor
    · have := neg_abs_le (e (q i) - (m * s : K) * (e (p i) - Ep)); push_cast; linarith
    · have := le_abs_self (e (q i) - (m * s : K) * (e (p i) - Ep)); push_cast; linarith
  unfold stepCoeff
  simp only []
  rw [← hs_def, ← hm_def, hQ, hP]
  rw [step_algebra (x (p i)) (x (q i)) s m (hx _) (hx _) hs hm (a i) _ _ (e (q i)) rfl hr]
  have hm2 : |(m : K)| = 2 := by rcases hm with hm | hm <;> rw [hm] <;> norm_num
  rw [add_sub_cancel_left, abs_div, hm2]
  linarith [he (q i)]

/-- The decoder with noisy data: coefficients within `ε / 2`. -/
theorem decodeCoeffs_noisy {g : Fin n → ι → ℤ} {p q : Fin n → ι} (h : TwoPixel g p q)
    (hq : ∀ i j, j ≠ i → g j (q i) = 0) {x : ι → ℤ} (hx : IsBinary x) (a : Fin n → K) (e : ι → K) (ε : K)
    (he : ∀ z, |e z| ≤ ε) (hε : ∀ i, (6 + 2 * ∑ j, if j < i then |(g j (p i) : K)| else 0) * ε < 1) (i : Fin n) :
    |decodeCoeffs g p q (fun z => synth g x a z + e z) i - a i| ≤ ε / 2 := by
  have claim : ∀ k, ∀ j : Fin n, j.val < k →
      |coeffsUpTo g p q (fun z => synth g x a z + e z) k j - a j| ≤ ε / 2 := by
    intro k
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · simp only [coeffsUpTo, hlt, ite_true]; exact ih j hlt
      · simp only [coeffsUpTo, heq, lt_irrefl, ite_false, ite_true]
        refine step_noisy h hq hx a _ e ε he j (hε j) fun j' hj' => ih j' ?_
        rw [← heq]; exact hj'
  exact claim n i i.isLt

/-- The decoder with noisy data: the pixel `z` is right when `(2 + ∑ |g i z|) ε < 1`. -/
theorem decodeImage_noisy {g : Fin n → ι → ℤ} {p q : Fin n → ι} (h : TwoPixel g p q)
    (hq : ∀ i j, j ≠ i → g j (q i) = 0) {x : ι → ℤ} (hx : IsBinary x) (a : Fin n → K) (e : ι → K) (ε : K)
    (he : ∀ z, |e z| ≤ ε) (hε : ∀ i, (6 + 2 * ∑ j, if j < i then |(g j (p i) : K)| else 0) * ε < 1) (z : ι)
    (hz : (2 + ∑ i, |(g i z : K)|) * ε < 1) :
    decodeImage g p q (fun z => synth g x a z + e z) z = x z := by
  unfold decodeImage
  set c := decodeCoeffs g p q (fun z => synth g x a z + e z)
  have hc := decodeCoeffs_noisy h hq hx a e ε he hε
  rw [round_eq_iff]
  have hval : synth g x a z + e z - ∑ i, c i * (g i z : K) = (x z : K) + (e z - ∑ i, (c i - a i) * (g i z : K)) := by
    unfold synth
    have : ∑ i, (c i - a i) * (g i z : K) = ∑ i, c i * (g i z : K) - ∑ i, a i * (g i z : K) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring
  rw [hval]
  have hb : |∑ i, (c i - a i) * (g i z : K)| ≤ ε / 2 * ∑ i, |(g i z : K)| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)
  have herr : |e z - ∑ i, (c i - a i) * (g i z : K)| < 1 / 2 := by
    calc |e z - ∑ i, (c i - a i) * (g i z : K)| ≤ |e z| + |∑ i, (c i - a i) * (g i z : K)| := abs_sub _ _
      _ ≤ ε + ε / 2 * ∑ i, |(g i z : K)| := add_le_add (he z) hb
      _ < 1 / 2 := by nlinarith
  constructor
  · have := neg_abs_le (e z - ∑ i, (c i - a i) * (g i z : K)); linarith
  · have := le_abs_self (e z - ∑ i, (c i - a i) * (g i z : K)); linarith

end Generic

/-! ### The limit 1/6 (no decoder does better) -/

theorem sharp_limit [DecidableEq ι] (g : Fin n → ι → ℤ) (i : Fin n) (q : ι) (hq : g i q = 2 ∨ g i q = -2)
    (hrest : ∀ z, z ≠ q → |g i z| ≤ 1) :
    ∃ (x x' : ι → ℤ) (a a' : Fin n → ℝ) (y : ι → ℝ), IsBinary x ∧ IsBinary x' ∧ x ≠ x' ∧
      (∀ z, |y z - synth g x a z| ≤ 1 / 6) ∧ (∀ z, |y z - synth g x' a' z| ≤ 1 / 6) := by
  -- x = 0, x' = indicator of q, a = 0, a' = c at i with c = -2 / (3 m); y = half the difference
  set c : ℝ := -2 / (3 * (g i q : ℝ)) with hc
  let x' : ι → ℤ := fun z => if z = q then 1 else 0
  let a' : Fin n → ℝ := fun j => if j = i then c else 0
  let D : ι → ℝ := fun z => (x' z : ℝ) + c * (g i z : ℝ)
  refine ⟨0, x', 0, a', fun z => D z / 2, fun _ => Or.inl rfl, fun z => ?_, ?_, ?_, ?_⟩
  · by_cases hz : z = q <;> simp [x', hz]
  · intro h0
    have := congrFun h0 q
    simp [x'] at this
  · have hD : ∀ z, |D z| ≤ 1 / 3 := by
      intro z
      by_cases hz : z = q
      · subst hz
        rcases hq with hq | hq <;> simp [D, x', c, hq] <;> norm_num [abs_div]
      · have h1 : |(g i z : ℝ)| ≤ 1 := by exact_mod_cast hrest z hz
        have hcabs : |c| = 1 / 3 := by rcases hq with hq | hq <;> simp [c, hq] <;> norm_num [abs_div]
        simp only [D, x', hz, ite_false, Int.cast_zero, zero_add, abs_mul, hcabs]
        nlinarith [abs_nonneg (g i z : ℝ)]
    intro z
    simp only [synth, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
    rw [abs_div]; norm_num
    linarith [hD z]
  · have hD : ∀ z, |D z| ≤ 1 / 3 := by
      intro z
      by_cases hz : z = q
      · subst hz
        rcases hq with hq | hq <;> simp [D, x', c, hq] <;> norm_num [abs_div]
      · have h1 : |(g i z : ℝ)| ≤ 1 := by exact_mod_cast hrest z hz
        have hcabs : |c| = 1 / 3 := by rcases hq with hq | hq <;> simp [c, hq] <;> norm_num [abs_div]
        simp only [D, x', hz, ite_false, Int.cast_zero, zero_add, abs_mul, hcabs]
        nlinarith [abs_nonneg (g i z : ℝ)]
    intro z
    have hs : synth g x' a' z = D z := by
      simp only [synth, D, a']
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    rw [hs]
    have : D z / 2 - D z = -(D z / 2) := by ring
    rw [this, abs_neg, abs_div]; norm_num
    linarith [hD z]

end XrayMath.Rounding
