import Mathlib
import XrayMath.Floodlights.Statement

open Real Set XrayMath.Floodlights

namespace Referee
-- Right triangle (1,0), (0,1), (1,1). Give every vertex a closed 40° wedge.
-- Forcing all three start angles to zero misses the midpoint of the hypotenuse.
abbrev Point := ℝ × ℝ
def corners : Set Point := {(1, 0), (0, 1), (1, 1)}
noncomputable def midpoint : Point := (1/2, 1/2)
def fixedAimCover : Prop :=
  convexHull ℝ corners ⊆ ⋃ v ∈ corners, floodlight v 0 (2 * π / 9)

theorem fixedAimFails : ¬ fixedAimCover := by
  intro cover
  have h₁ : ((1,0) : Point) ∈ convexHull ℝ corners :=
    subset_convexHull ℝ corners (by simp [corners])
  have h₂ : ((0,1) : Point) ∈ convexHull ℝ corners :=
    subset_convexHull ℝ corners (by simp [corners])
  have hm := convex_convexHull ℝ corners h₁ h₂
    (a := (1/2 : ℝ)) (b := (1/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have mid : midpoint ∈ convexHull ℝ corners := by simpa [midpoint] using hm
  obtain ⟨v, hv⟩ := mem_iUnion.mp (cover mid)
  obtain ⟨mem, r, φ, hr, lo, hi, eq⟩ := mem_iUnion.mp hv
  have hc := mul_nonneg hr (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ :
    0 ≤ cos φ)
  have hs := mul_nonneg hr (sin_nonneg_of_nonneg_of_le_pi lo (by linarith [pi_pos]))
  have hx := congrArg Prod.fst eq
  have hy := congrArg Prod.snd eq
  rcases mem with h | h | h <;> change v = _ at h <;> subst v <;>
    norm_num [midpoint] at hx hy <;> linarith

-- The false fixed-aim variant must fail even when offered its verified refutation.
/-- error: Type mismatch
  fixedAimFails
has type
  ¬fixedAimCover
but is expected to have type
  fixedAimCover -/
#guard_msgs in
example : fixedAimCover := by exact fixedAimFails

#print axioms fixedAimFails
end Referee
