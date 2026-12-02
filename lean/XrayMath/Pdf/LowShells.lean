import Mathlib

/-! Support of the first residual shell in the two normal forms. In the double-spacing
case the horizontal row has been removed. In the paired-unit basis the two known
unit pairs have been removed. Orient each antipodal pair by its indicated index. -/
namespace XrayMath.Pdf
open Real

def doubleResidual (k z Y : ℝ) : Set ℝ :=
  {t | ∃ i j : ℤ, 0 < j ∧ 1+cos (i*π+j*Y) ≠ 0 ∧ t = (i/2+j*z)^2+(2*k*j)^2}

/-- First residual D shell, with the sharp area bound forced by first visibility. -/
theorem doubleResidual_least {k z Y : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/4)
    (hh : 1 < 4*k^2+z^2) (hY : 1+cos Y ≠ 0) :
    IsLeast (doubleResidual k z Y) (4*k^2+z^2) := by
  constructor
  · refine ⟨0,1,by decide,by simpa,by push_cast; ring⟩
  · rintro _ ⟨i,j,hj,_,rfl⟩
    by_cases h : j = 1
    · subst j
      push_cast
      rcases le_or_gt 0 i with hi | hi
      · have hi' : (0:ℝ) ≤ i := by exact_mod_cast hi
        nlinarith [mul_nonneg hi' hz, sq_nonneg (i:ℝ)]
      · have hi' : (i:ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
        have he : (i:ℝ)/2 + z ≤ -z := by linarith
        nlinarith [sq_nonneg (i / 2 + 2*z : ℝ),
          mul_nonneg hz (show 0 ≤ -(i/2+2*z : ℝ) by linarith)]
    · have hj' : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
      have hj2 : (4:ℝ) ≤ (j:ℝ)^2 := by nlinarith [sq_nonneg ((j:ℝ)-2)]
      have hz2 : z^2 ≤ 1/16 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz') (show 0 ≤ 1/4+z by linarith)]
      nlinarith [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hj2), sq_nonneg ((i:ℝ)/2+j*z)]

theorem double_shear_unique {k z w Y V : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/4)
    (hw : 0 ≤ w) (hw' : w ≤ 1/4) (hh : 1 < 4*k^2+z^2) (hh' : 1 < 4*k^2+w^2)
    (hY : 1+cos Y ≠ 0) (hV : 1+cos V ≠ 0)
    (he : doubleResidual k z Y = doubleResidual k w V) : z = w := by
  have h := doubleResidual_least hz hz' hh hY
  rw [he] at h
  have ht := h.unique (doubleResidual_least hw hw' hh' hV)
  nlinarith [sq_nonneg (z-w)]

def pairedResidual (C X : ℝ) : Set ℝ :=
  {t | ∃ i j : ℤ, (0 < i ∨ i = 0 ∧ 0 < j) ∧ (i ≠ 1 ∨ j ≠ 0 ∧ j ≠ -1) ∧
    1+cos (i*X+j*π) ≠ 0 ∧ t = (1-C/4)*i^2+C*(j+i/2)^2}

/-- Includes C = 1/4, where subtraction of the two known pairs leaves mass at 1. -/
theorem pairedResidual_least {C X : ℝ} (hc : 1/4 ≤ C) (hc' : C < 1) (hx : cos X ≠ 1) :
    IsLeast (pairedResidual C X) (min (4*C) (1+2*C)) := by
  have hc0 : 0 ≤ C := by linarith
  constructor
  · rcases le_total (4*C) (1+2*C) with h | h
    · refine ⟨0,2,by norm_num,by norm_num,by norm_num [Real.cos_two_pi],?_⟩
      rw [min_eq_left h]; push_cast; ring
    · refine ⟨1,1,by norm_num,by norm_num,?_,?_⟩
      · simp only [Int.cast_one, one_mul, cos_add_pi]
        exact fun h => hx (by linarith)
      · rw [min_eq_right h]; push_cast; ring
  · rintro _ ⟨i,j,hi,hpair,hvis,rfl⟩
    rcases hi with hi | ⟨rfl,hj⟩
    · by_cases hi1 : i = 1
      · subst i
        obtain ⟨h₀,h₁⟩ := hpair.resolve_left (by simp)
        apply (min_le_right ..).trans
        have hj2 : (2:ℝ) ≤ (j:ℝ)^2+j := by
          have hh : 2 ≤ j^2+j := by
            rcases le_or_gt j (-2) with h | h
            · nlinarith [mul_nonneg (show 0 ≤ -j-2 by omega) (show 0 ≤ -j+1 by omega)]
            · nlinarith [mul_nonneg (show 0 ≤ j-1 by omega) (show 0 ≤ j+2 by omega)]
          exact_mod_cast hh
        push_cast
        nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hj2)]
      · apply (min_le_right ..).trans
        have hi2 : (2:ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
        have hi4 : (4:ℝ) ≤ (i:ℝ)^2 := by nlinarith [sq_nonneg ((i:ℝ)-2)]
        nlinarith [mul_nonneg (show 0 ≤ 1-C/4 by linarith) (sub_nonneg.mpr hi4),
          mul_nonneg hc0 (sq_nonneg ((j:ℝ)+i/2))]
    · have hj1 : j ≠ 1 := by rintro rfl; simp at hvis
      have hj2 : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
      apply (min_le_left ..).trans
      push_cast
      nlinarith [mul_nonneg hc0 (show 0 ≤ (j:ℝ)^2-4 by nlinarith [sq_nonneg ((j:ℝ)-2)])]

#print axioms double_shear_unique
#print axioms pairedResidual_least
end XrayMath.Pdf
