import Mathlib

open Filter Real
open scoped Topology

namespace XrayMath.Pdf

/-- An identically vanishing exponential sum has no first nonzero coefficient. -/
theorem expSeries_injective_zero (a : ℝ → ℝ)
    (hfinite : ∀ T, {t | a t ≠ 0 ∧ t ≤ T}.Finite)
    (hsum : Summable fun t => a t * exp (-t))
    (hzero : ∀ s : ℝ, 0 < s → ∑' t, a t * exp (-s * t) = 0) :
    ∀ t, a t = 0 := by
  classical
  by_contra! hn
  obtain ⟨T, hT⟩ := hn
  obtain ⟨r, ⟨hr, hrT⟩, hmin⟩ := Set.exists_min_image _ id (hfinite T) ⟨T, hT, le_rfl⟩
  have hleast (t : ℝ) (ht : t < r) : a t = 0 := by
    by_contra h
    exact ht.not_ge (hmin t ⟨h, ht.le.trans hrT⟩)
  let f (s t : ℝ) := a t * exp (s * (r - t))
  have hlim : Tendsto (fun s => ∑' t, f s t) atTop (𝓝 (a r)) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (g := fun t => if t = r then a r else 0) (f := f)
      (hsum.norm.mul_left (exp r)) (fun t => ?_) ?_
    · simpa using h
    · rcases lt_trichotomy t r with ht | rfl | ht
      · simp [f, hleast t ht, ht.ne]
      · simp [f]
      · simpa [f, ht.ne', Function.comp_def] using
          (Real.tendsto_exp_atBot.comp
            (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr ht))).const_mul (a t)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs t
      by_cases ht : t < r
      · simp [f, hleast t ht]
      · simp only [f, norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        rw [mul_left_comm, ← exp_add]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (abs_nonneg _)
  have hz : ∀ᶠ s : ℝ in atTop, (∑' t, f s t) = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have he (t : ℝ) : f s t = exp (s*r) * (a t * exp (-s*t)) := by
      rw [mul_left_comm, ← exp_add]
      unfold f
      congr 2
      ring
    simp only [he, tsum_mul_left, hzero s hs, mul_zero]
  exact hr (tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm)))

/-- Equality of absolutely convergent exponential series on a joint support
finite below each cutoff implies equality of their real coefficients. -/
theorem expSeries_injective (a b : ℝ → ℝ)
    (hfinite : ∀ T, {t | (a t ≠ 0 ∨ b t ≠ 0) ∧ t ≤ T}.Finite)
    (ha : ∀ s : ℝ, 0 < s → Summable fun t => a t * exp (-s*t))
    (hb : ∀ s : ℝ, 0 < s → Summable fun t => b t * exp (-s*t))
    (he : ∀ s : ℝ, 0 < s → (∑' t, a t * exp (-s*t)) = ∑' t, b t * exp (-s*t)) :
    a = b := by
  have hd := expSeries_injective_zero (fun t => a t - b t)
  have h := hd (fun T => (hfinite T).subset fun t ht =>
    ⟨by by_contra! hh; exact ht.1 (by simp [hh]), ht.2⟩)
    (by simpa [sub_mul] using (ha 1 one_pos).sub (hb 1 one_pos))
    (fun s hs => by simp_rw [sub_mul]; rw [(ha s hs).tsum_sub (hb s hs), he s hs, sub_self])
  exact funext fun t => sub_eq_zero.mp (h t)

#print axioms expSeries_injective
end XrayMath.Pdf
