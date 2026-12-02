import XrayMath.Pdf.ShellResidual

namespace XrayMath.Pdf
open Real
noncomputable section

theorem primitive_unit_cover {K s : ℝ} (hk : 15/64 < K) (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    {i j : ℤ} (hu : Upper (i,j)) (he : rowForm 1 s K (i,j) = 1) :
    (i,j) ∈ ({(1,0),(0,1),(-1,1),(0,2),(-1,2)} : Finset Index₂) := by
  change 0 < j ∨ j = 0 ∧ 0 < i at hu
  change (1*(i:ℝ)+s*j)^2+K*j^2 = 1 at he
  have hj0 : 0 ≤ j := by omega
  have hj2 : j ≤ 2 := by
    by_contra! hn
    have h₁ : (3:ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
    have h₂ : (9:ℝ) ≤ (j:ℝ)^2 := by nlinarith [sq_nonneg ((j:ℝ)-3)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ K) (sub_nonneg.mpr h₂),sq_nonneg ((i:ℝ)+s*j)]
  interval_cases j
  · norm_num at he
    have hi : i = 1 := by
      by_contra hn
      have hh : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
      rcases he with h | h <;> first | contradiction | linarith
    simp [hi]
  all_goals
    norm_num at he
    have hi0 : -1 ≤ i := by
      by_contra! hn
      have h : (i:ℝ) ≤ -2 := by exact_mod_cast (show i ≤ -2 by omega)
      first | nlinarith [sq_nonneg ((i:ℝ)+s+1)] | nlinarith [sq_nonneg ((i:ℝ)+s*2+1)]
    have hi1 : i ≤ 0 := by
      by_contra! hn
      have h : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
      first | nlinarith [sq_nonneg ((i:ℝ)+s-1)] | nlinarith [sq_nonneg ((i:ℝ)+s*2-1)]
    interval_cases i <;> simp

private theorem odd_second_impossible {K s X Y : ℝ} (hk : 15/64 < K) (hs' : s ≤ 1/2)
    (hf : FirstAtOne (rowForm 1 s K) X Y) (hx : cos X < 1) :
    rowForm 1 s K (-1,2) ≠ 1 := by
  intro he
  norm_num [rowForm] at he
  have hk' : K ≤ 1/4 := by nlinarith [sq_nonneg (-1+s*2)]
  have hs : 3/8 < s := by
    by_contra! hn
    nlinarith [sq_nonneg (-1+s*2+1/4)]
  have hsq : s^2 ≤ 1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs') (by linarith : 0 ≤ 1/2+s)]
  have hb := hf (0,1)
  have hd := hf (-1,1)
  norm_num [rowForm,pairMass] at hb hd
  have hY : cos Y = -1 := by
    by_contra h
    have := hb (by nlinarith [sq_nonneg s]) (fun he => h (by linarith))
    linarith
  have hy := sin_eq_zero_iff_cos_eq.mpr (Or.inr hY)
  have hsq' : (-1+s)^2 ≤ (5/8:ℝ)^2 := by
    rw [show (-1+s)^2 = (1-s)^2 by ring]
    apply (sq_le_sq₀ (by linarith) (by norm_num)).mpr
    linarith
  have := hd (by nlinarith [sq_nonneg (-1+s)]) (by rw [cos_add,hY,hy]; simp; linarith)
  nlinarith

private theorem extinct_of_three_units {X Y : ℝ} (hx : cos X ≠ -1)
    (h : 1+cos X+cos Y+cos (Y-X) = 0) : cos Y = -1 ∨ cos (Y-X) = -1 := by
  have h₂ : cos X = 2*cos (X/2)^2-1 := by
    simpa only [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0), show 2*(X/2) = X by ring]
      using cos_two_mul (X/2)
  have hsum := cos_add_cos Y (Y-X)
  rw [show (Y+(Y-X))/2 = Y-X/2 by ring,show (Y-(Y-X))/2 = X/2 by ring] at hsum
  have hz : cos (X/2) ≠ 0 := fun he => hx (by rw [h₂,he]; ring)
  have he : cos (Y-X/2) = cos (π-X/2) := by
    rw [cos_pi_sub]
    apply mul_right_cancel₀ hz
    nlinarith
  rcases Angle.cos_eq_iff_coe_eq_or_eq_neg.mp he with h | h
  · left
    simp only [Angle.coe_sub,sub_left_inj] at h
    exact (congrArg Angle.cos h).trans cos_pi
  · right
    have hd : ((Y-X : ℝ) : Angle) = -((π:ℝ) : Angle) := by
      rw [show Y-X = (Y-X/2)-X/2 by ring,Angle.coe_sub,h,Angle.coe_sub]
      abel
    exact (Angle.cos_eq_iff_coe_eq_or_eq_neg.mpr (Or.inr hd)).trans cos_pi

/-- At unit mass four, a partially occupied horizontal pair has a complementary
unit pair in row one. This includes the three-unit-direction case. -/
theorem primitive_unit_mate {K s X Y : ℝ} (hk : 15/64 < K) (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (hf : FirstAtOne (rowForm 1 s K) X Y) (hx : -1 < cos X ∧ cos X < 1)
    (hw : coordWeight (rowForm 1 s K) X Y 1 = 4) :
    ∃ i : ℤ, rowForm 1 s K (i,1) = 1 ∧ cos (i*X+Y) = -cos X := by
  classical
  have ho := odd_second_impossible hk hs' hf hx.2
  have heven (h : rowForm 1 s K (0,2) = 1) : cos (2*Y) = 1 := by
    have hb := hf (0,1)
    norm_num [pairMass,rowForm] at hb h
    have hy : cos Y = -1 := by
      by_contra hc
      have := hb (by nlinarith [sq_nonneg s]) (fun h => hc (by linarith))
      nlinarith
    rw [cos_two_mul,hy]; norm_num
  let Q := rowForm 1 s K
  have hw' : 2*(1+cos X) +
      (if Q (0,1) = 1 then 2*(1+cos Y) else 0) +
      (if Q (-1,1) = 1 then 2*(1+cos (Y-X)) else 0) +
      (if Q (0,2) = 1 then 4 else 0) = 4 := by
    rw [coordWeight_eval _ (fun ⟨i,j⟩ hu he _ => primitive_unit_cover hk hs hs' hu he)] at hw
    have h₀ : Q (1,0) = 1 := by simp [Q,rowForm]
    change (∑ z ∈ _, shellTerm Q X Y 1 z) = 4 at hw
    have hn : Q (-1,2) ≠ 1 := ho
    by_cases h : Q (0,2) = 1
    all_goals
      norm_num [shellTerm,Upper,pairMass,h₀,hn,h,sub_eq_add_neg,add_comm Y,heven] at hw ⊢
      first | linarith | skip
    have he := heven h
    rw [he] at hw
    linarith
  have hn : Q (0,2) ≠ 1 := by
    intro h
    rw [if_pos h] at hw'
    split_ifs at hw' <;> linarith [hx.1,neg_one_le_cos Y,neg_one_le_cos (Y-X)]
  rw [if_neg hn,add_zero] at hw'
  by_cases hb : Q (0,1) = 1
  · rw [if_pos hb] at hw'
    by_cases hd : Q (-1,1) = 1
    · rw [if_pos hd] at hw'
      obtain h | h := extinct_of_three_units (Y := Y) hx.1.ne' (by linarith)
      · exact ⟨-1,hd,by norm_num; rw [show -X+Y = Y-X by ring]; linarith⟩
      · exact ⟨0,hb,by simp; linarith⟩
    · exact ⟨0,hb,by rw [if_neg hd] at hw'; simp; linarith⟩
  · rw [if_neg hb] at hw'
    by_cases hd : Q (-1,1) = 1
    · rw [if_pos hd] at hw'
      exact ⟨-1,hd,by norm_num; rw [show -X+Y = Y-X by ring]; linarith⟩
    · rw [if_neg hd] at hw'
      linarith [hx.2]

#print axioms primitive_unit_cover
#print axioms primitive_unit_mate
end
end XrayMath.Pdf
