import XrayMath.Pdf.BasisTheta
import XrayMath.Pdf.Coefficients

namespace XrayMath.Pdf
open Real Filter
open scoped RealInnerProductSpace
noncomputable section

private def radiusSq (b : Cell) (v : Plane) (z : lattice b) := ‖(z : Plane)+v‖^2

/-- Regroup an absolutely convergent weighted series by its squared-distance shells. -/
private theorem group_shells (b : Cell) (v : Plane) (f : Plane → ℝ) (g : ℝ → ℝ)
    (hs : Summable fun z : lattice b => f z * g (radiusSq b v z)) :
    HasSum (fun t => (∑ x ∈ (shell_finite b v t).toFinset, f x) * g t)
      (∑' z : lattice b, f z * g (radiusSq b v z)) := by
  classical
  apply (hs.hasSum.tsum_fiberwise (radiusSq b v)).congr_fun
  intro t
  let e : ((radiusSq b v) ⁻¹' {t} : Set (lattice b)) ≃ (shell_finite b v t).toFinset :=
    { toFun := fun x => ⟨x.val.val, (shell_finite b v t).mem_toFinset.mpr ⟨x.val.prop,x.prop⟩⟩
      invFun := fun x => ⟨⟨x.val, ((shell_finite b v t).mem_toFinset.mp x.prop).1⟩,
        ((shell_finite b v t).mem_toFinset.mp x.prop).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Finset.sum_attach]
  have h (x : ((radiusSq b v) ⁻¹' {t} : Set (lattice b))) : radiusSq b v x.val = t := x.prop
  simp only [h]
  rw [tsum_mul_right]
  congr 1
  exact ((e.tsum_eq (fun x => f x.val)).trans (tsum_fintype _)).symm

private def kernel (s t : ℝ) := exp (-s*t)

private lemma kernel_summable (b : Cell) (v : Plane) {s : ℝ} (hs : 0 < s) :
    Summable fun z : lattice b => kernel s (radiusSq b v z) := by
  simpa only [kernel, radiusSq, neg_mul, show π * (s/π) = s by field_simp] using
    summable_shifted_gaussian b v (div_pos hs pi_pos)

private lemma count_transform (b : Cell) (v : Plane) {s : ℝ} (hs : 0 < s) :
    HasSum (fun t => (count b v t : ℝ) * kernel s t)
      ((∑' z : lattice b, kernel s (radiusSq b 0 z)) +
       ∑' z : lattice b, kernel s (radiusSq b v z)) := by
  have one (u : Plane) := group_shells b u (fun _ => 1) (kernel s)
    (by simpa only [one_mul] using kernel_summable b u hs)
  have h := (one 0).add (one v)
  convert h using 1
  · ext t
    simp [count, add_mul, Nat.card_coe_set_eq, (Set.ncard_eq_toFinset_card _ (shell_finite b v _)), (Set.ncard_eq_toFinset_card _ (shell_finite b 0 _))]
  · simp only [one_mul]

private def formFactor (v q : Plane) := 1 + cos (2*π*⟪q,v⟫)

private lemma reciprocal_summable (c : Cell) (v : Plane) {s : ℝ} (hs : 0 < s) :
    Summable fun q : lattice c => formFactor v q * kernel s (radiusSq c 0 q) := by
  apply ((kernel_summable c 0 hs).mul_left 2).of_norm_bounded
  intro q
  rw [Real.norm_eq_abs, abs_mul, kernel, abs_of_pos (exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact abs_le.mpr ⟨by unfold formFactor; linarith [neg_one_le_cos (2*π*⟪(q:Plane),v⟫)],
    by unfold formFactor; linarith [cos_le_one (2*π*⟪(q:Plane),v⟫)]⟩

private lemma weight_transform (b : Cell) (v : Plane) {s : ℝ} (hs : 0 < s) :
    HasSum (fun t => weight b v t * kernel s t)
      (∑' q : lattice (reciprocal b), formFactor v q * kernel s (radiusSq _ 0 q)) :=
  group_shells (reciprocal b) 0 _ _ (reciprocal_summable _ v hs)

private lemma shifted_real (b : Cell) (v : Plane) {τ : ℝ} (hτ : 0 < τ) :
    (∑' z : lattice b, kernel (π*τ) (radiusSq b v z)) = (τ * cellArea b)⁻¹ *
      ∑' q : lattice (reciprocal b), cos (2*π*⟪(q:Plane),v⟫) * kernel (π/τ) (radiusSq _ 0 q) := by
  have h := congrArg Complex.re (shifted_theta_lattice b v hτ)
  have hs := kernel_summable (reciprocal b) 0 (div_pos pi_pos hτ)
  have htw : Summable fun q : lattice (reciprocal b) =>
      (exp (-π / τ * ‖(q:Plane)‖^2) : ℂ) * phase ⟪(q:Plane),v⟫ := by
    apply hs.of_norm_bounded
    intro q
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    simp [kernel, radiusSq, phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im, neg_div]
  have hphase (x : ℝ) : (phase x).re = cos (2*π*x) := by
    simp [phase, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  rw [one_div, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_tsum htw] at h
  simpa only [← Complex.ofReal_tsum, Complex.ofReal_re, one_div, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, Complex.re_tsum htw, hphase, kernel, radiusSq, add_zero,
    neg_mul, neg_div, mul_comm (cos _) _] using h

private lemma cosine_summable (c : Cell) (v : Plane) {s : ℝ} (hs : 0 < s) :
    Summable fun q : lattice c => cos (2*π*⟪(q:Plane),v⟫) * kernel s (radiusSq c 0 q) := by
  apply (kernel_summable c 0 hs).of_norm_bounded
  intro q
  rw [Real.norm_eq_abs, abs_mul, kernel, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_left (exp_pos _).le (abs_le.mpr ⟨neg_one_le_cos _, cos_le_one _⟩)

private theorem count_poisson (b : Cell) (v : Plane) {τ : ℝ} (hτ : 0 < τ) :
    (∑' t, (count b v t : ℝ) * kernel (π*τ) t) = (τ * cellArea b)⁻¹ *
    ∑' t, weight b v t * kernel (π/τ) t := by
  have hs := div_pos pi_pos hτ
  rw [(count_transform b v (mul_pos pi_pos hτ)).tsum_eq,
    shifted_real b 0 hτ, shifted_real b v hτ, ← mul_add, (weight_transform b v hs).tsum_eq]
  simp only [inner_zero_right, mul_zero, cos_zero, one_mul]
  rw [← (kernel_summable _ 0 hs).tsum_add (cosine_summable _ v hs)]
  congr 1
  apply tsum_congr
  intro q
  simp [formFactor, add_mul]

private lemma count_negative (b : Cell) (v : Plane) {t : ℝ} (ht : t < 0) : count b v t = 0 := by
  have h (u : Plane) : shell b u t = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    (fun x hx => ht.not_ge (hx.2 ▸ sq_nonneg ‖x+u‖))
  simp [count, h]

/-- Scaled direct counts give the same scaling of reciprocal weights per cell area.
Taking the scale to be one half permits comparison with a one-site Bravais count. -/
theorem scaled_weight_of_counts (b c : Cell) (v w : Plane) (l : ℝ)
    (he : ∀ t : ℝ, 0 ≤ t → (count b v t : ℝ) = l * count c w t) :
    ∀ t, (cellArea b)⁻¹ * weight b v t = l * ((cellArea c)⁻¹ * weight c w t) := by
  have he' (t : ℝ) : (count b v t : ℝ) = l * count c w t := by
    rcases le_or_gt 0 t with ht | ht
    · exact he t ht
    · simp only [count_negative _ _ ht, Nat.cast_zero, mul_zero]
  let coeff (d : Cell) (u : Plane) (t : ℝ) := (cellArea d)⁻¹ * weight d u t
  have hs (d : Cell) (u : Plane) (s : ℝ) (h : 0 < s) :
      Summable fun t => coeff d u t * exp (-s*t) := by
    simpa [coeff, mul_assoc, kernel] using ((weight_transform d u h).summable.mul_left (cellArea d)⁻¹)
  have eqc : coeff b v = fun t => l * coeff c w t := by
    apply expSeries_injective _ _ _ (hs b v) (fun s h => by simpa only [mul_assoc] using (hs c w s h).mul_left l)
    · intro s h
      have hτ := div_pos pi_pos h
      have h₁ := count_poisson b v hτ
      have h₂ := count_poisson c w hτ
      simp only [he', mul_assoc, tsum_mul_left, h₂] at h₁
      have hh := h₁.symm
      rw [show π/(π/s) = s by field_simp] at hh
      simp only [mul_inv_rev, mul_assoc, mul_left_comm (cellArea _)⁻¹ (π/s)⁻¹] at hh
      rw [mul_left_comm l (π/s)⁻¹] at hh
      have hc := mul_left_cancel₀ (inv_ne_zero hτ.ne') hh
      simpa only [coeff, mul_assoc, tsum_mul_left, kernel] using hc
    · intro T
      refine ((weight_support_finite b v T).union (weight_support_finite c w T)).subset ?_
      intro t ht
      rcases ht with ⟨h | h, hT⟩
      · exact Or.inl ⟨fun hz => h (by simp [coeff,hz]),hT⟩
      · exact Or.inr ⟨fun hz => h (by simp [coeff,hz]),hT⟩
  exact congrFun eqc

/-- Direct per-site counts determine both the cell area and every finite reciprocal shell weight. -/
theorem area_weight_of_counts (b c : Cell) (v w : Plane)
    (he : ∀ t : ℝ, 0 ≤ t → count b v t = count c w t) :
    cellArea b = cellArea c ∧ ∀ t, weight b v t = weight c w t := by
  have eqc := scaled_weight_of_counts b c v w 1 (fun t ht => by simp [he t ht])
  have harea : cellArea b = cellArea c := by simpa [weight_zero] using eqc 0
  exact ⟨harea, fun t => by simpa [harea, (cellArea_pos c).ne'] using eqc t⟩

/-- A mixed direct equality forces the index-two area ratio and the pure Bravais weights. -/
theorem bravais_weights_of_counts (b c : Cell) (v : Plane)
    (he : ∀ t : ℝ, 0 ≤ t → count b v t = Nat.card (shell c 0 t)) :
    cellArea b = 2 * cellArea c ∧ ∀ t, weight b v t = weight c 0 t := by
  have eqc := scaled_weight_of_counts b c v 0 (1/2) (fun t ht => by
    rw [he t ht, count]; push_cast; ring)
  have harea : cellArea b = 2 * cellArea c := by
    have h := eqc 0
    rw [weight_zero, weight_zero] at h
    field_simp [(cellArea_pos b).ne', (cellArea_pos c).ne'] at h
    linarith
  refine ⟨harea, fun t => ?_⟩
  have h := eqc t
  rw [harea] at h
  field_simp [(cellArea_pos c).ne'] at h
  linarith

#print axioms bravais_weights_of_counts
#print axioms area_weight_of_counts
end
end XrayMath.Pdf
