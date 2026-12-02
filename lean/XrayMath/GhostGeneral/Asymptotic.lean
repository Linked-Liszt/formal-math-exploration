import XrayMath.GhostGeneral.Sharp

namespace XrayMath.GhostGeneral

private theorem log_square (h : ℕ) (hh : 4 ≤ h) : h^2 ≤ 2^h := by
  induction h,hh using Nat.le_induction with
  | base => decide
  | succ h low ih => rw [pow_succ 2]; nlinarith

theorem asymptotic_proved : AsymptoticTarget := by
  intro ε pos
  obtain ⟨H,large⟩ := exists_nat_gt (1/ε)
  refine ⟨max 1024 (2^H),fun m hm D F G pair => ?_⟩
  have thousand : 1024 ≤ m := le_trans (le_max_left ..) hm
  have powH : 2^H ≤ m := le_trans (le_max_right ..) hm
  let h := Nat.log 2 m
  have four : 4 ≤ h := Nat.le_log_of_pow_le (by decide) (by omega)
  have Hh : H ≤ h := Nat.le_log_of_pow_le (by decide) powH
  have square : h^2 ≤ m := (log_square h four).trans (Nat.pow_log_le_self _ (by omega))
  have scale : 1 ≤ (h : ℝ)*ε := by
    have HH : (H : ℝ) ≤ h := by exact_mod_cast Hh
    exact ((div_lt_iff₀ pos).mp (large.trans_le HH)).le
  have sq : (h:ℝ)^2 ≤ m := by exact_mod_cast square
  have loss : (h:ℝ) ≤ ε*m := by
    nlinarith [mul_le_mul_of_nonneg_right scale (show (0:ℝ) ≤ h by positivity),
      mul_le_mul_of_nonneg_left sq pos.le]
  let s := (m+2)/3
  let r := s-h
  have sharp : r*(m+2-r) ≤ 2*F.card := sharp_proved m thousand D F G pair
  have rs : r ≤ s := Nat.sub_le _ _
  have thirds : m ≤ 3*s ∧ 3*s ≤ m+2 := by dsimp [s]; omega
  have low : (m:ℝ) ≤ 3*((r:ℝ)+h) := by exact_mod_cast (show m ≤ 3*(r+h) by dsimp [r]; omega)
  have high : 2*(m:ℝ) ≤ 3*((m+2-r:ℕ):ℝ) := by exact_mod_cast (show 2*m ≤ 3*(m+2-r) by omega)
  have bound : (r:ℝ)*(m+2-r:ℕ) ≤ 2*F.card := by exact_mod_cast sharp
  have hr := mul_le_mul_of_nonneg_left high (show (0:ℝ) ≤ r by positivity)
  have hm₀ : (0:ℝ) ≤ m := by positivity
  nlinarith [mul_le_mul_of_nonneg_right low hm₀, mul_le_mul_of_nonneg_right loss hm₀,
    mul_nonneg pos.le (sq_nonneg (m:ℝ))]

#print axioms asymptotic_proved
end XrayMath.GhostGeneral
