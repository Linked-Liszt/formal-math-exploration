import XrayMath.Laue.Statement

namespace XrayMath.Laue

theorem harmonic_result : HarmonicTarget := by
  intro d s hd
  constructor
  · rintro ⟨n,hn,he⟩
    exact ⟨n,hn,(eq_div_iff (by positivity)).mpr (by linarith)⟩
  · rintro ⟨n,hn,rfl⟩
    exact ⟨n,hn,by field_simp⟩

private theorem ordered_window {d a b : ℝ} {N m n : ℕ} (ha : 0 < a)
    (hw : b * N < a * (N + 1)) (hm : 0 < m) (hmN : m ≤ N) (hn : m < n)
    (hmw : d / m ≤ b) (hnw : a ≤ d / n) : False := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast (lt_trans hm hn)
  have h₁ := (div_le_iff₀ hm').mp hmw
  have h₂ := (le_div_iff₀ hn').mp hnw
  have h₃ : (m:ℝ) + 1 ≤ n := by exact_mod_cast hn
  have h₄ : (m:ℝ) ≤ N := by exact_mod_cast hmN
  by_cases h : b < a
  · nlinarith [mul_lt_mul_of_pos_right h hm', mul_le_mul_of_nonneg_left h₃ ha.le]
  · nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (sub_nonneg.mpr h₄),
       mul_le_mul_of_nonneg_left h₃ ha.le]

theorem window_result : WindowTarget := by
  intro d a b N m n hd ha hw hm hmN hn hnN hmw hnw
  rcases lt_trichotomy m n with h|h|h
  · exact (ordered_window ha hw hm hmN h hmw.2 hnw.1).elim
  · exact h
  · exact (ordered_window ha hw hn hnN h hnw.2 hmw.1).elim

/-- Bézout form of primitivity. All integral points on the line are integral multiples. -/
theorem integer_order {p k : I → ℤ} (primitive : ∃ u : I → ℤ, ∑ i, u i * p i = 1)
    {t : ℝ} (hk : castIndex k = t • castIndex p) : ∃ n : ℤ, t = n ∧ k = n • p := by
  obtain ⟨u,hu⟩ := primitive
  have hp : ∑ i, (u i : ℝ) * (p i : ℝ) = 1 := by exact_mod_cast hu
  have entries (i : I) : (k i : ℝ) = t * (p i : ℝ) := congrFun hk i
  have ht : ((∑ i, u i * k i : ℤ) : ℝ) = t := by
    push_cast
    simp_rw [entries, mul_left_comm (u _ : ℝ) t]
    rw [← Finset.mul_sum,hp,mul_one]
  refine ⟨_,ht.symm,funext fun i => ?_⟩
  change k i = (∑ j, u j * k j) * p i
  exact_mod_cast (show (k i : ℝ) = ((∑ j, u j * k j : ℤ) : ℝ) * (p i : ℝ) by rw [ht,entries])

/-- Exact interval of admissible orders, with positive lengths and positive prior endpoints. -/
theorem admissible_orders {d a b : ℝ} {n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) :
    d / (n : ℝ) ∈ Set.Icc a b ↔ d / b ≤ n ∧ (n : ℝ) ≤ d / a := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Set.mem_Icc, le_div_iff₀ h, div_le_iff₀ h, div_le_iff₀ hb, le_div_iff₀ ha]
  rw [and_comm]
  simp [mul_comm]

/-- Sharp uniform adjacent-order gap for orders through N+1. -/
theorem sharp_window {d a b : ℝ} {N m n : ℕ} (ha : 0 < a)
    (hw : b * N < a * (N + 1)) (hm : 0 < m) (hmN : m ≤ N+1)
    (hn : 0 < n) (hnN : n ≤ N+1) (hmw : d / m ∈ Set.Icc a b)
    (hnw : d / n ∈ Set.Icc a b) : m = n := by
  rcases lt_trichotomy m n with h|h|h
  · exact (ordered_window ha hw hm (by omega) h hmw.2 hnw.1).elim
  · exact h
  · exact (ordered_window ha hw hn (by omega) h hnw.2 hmw.1).elim

/-- For a specified integral index h, an order can be factored off exactly
when it divides every coordinate, equivalently when it divides the content. -/
theorem index_divisors (h : I → ℤ) (n : ℕ) :
    (∃ k : I → ℤ, h = (n : ℤ) • k) ↔ ∀ i, (n : ℤ) ∣ h i := by
  constructor
  · rintro ⟨k,rfl⟩ i
    exact ⟨k i,rfl⟩
  · intro hd
    choose k hk using hd
    exact ⟨k,funext hk⟩

end XrayMath.Laue
