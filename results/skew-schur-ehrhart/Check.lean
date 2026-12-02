import Mathlib

namespace SkewSchur
open Polynomial

/-- Four times the two-row Jacobi–Trudi determinant for three letters.
The two overhangs and the overlap have lengths x+1, y+1, z+1. -/
def count4 (x y z n : ℝ) : ℝ :=
  let a := x + z + 2
  let b := y + z + 2
  let c := z + 1
  (a*n+2)*(a*n+1)*(b*n+2)*(b*n+1) -
    ((a+b-c)*n+3)*((a+b-c)*n+2)*(c*n+1)*(c*n)

/-- Coefficients of (1-t)^5 times the count series, scaled by four. -/
noncomputable def numerator4 (x y z : ℝ) : ℝ[X] :=
  let f := count4 x y z
  C (f 0) + C (f 1 - 5*f 0)*X +
    C (f 2 - 5*f 1 + 10*f 0)*X^2 +
    C (f 3 - 5*f 2 + 10*f 1 - 10*f 0)*X^3 +
    C (f 4 - 5*f 3 + 10*f 2 - 10*f 1 + 5*f 0)*X^4

private theorem split_quartic (p : ℝ[X]) (hp : p.natDegree ≤ 4)
    (h₁ : p.eval (-8) < 0) (h₂ : 0 < p.eval (-1))
    (h₃ : p.eval (-1/10) < 0) (h₄ : 0 < p.eval 0) : p.Splits := by
  obtain ⟨a, ha, ea⟩ := intermediate_value_Ioo (by norm_num : (-8:ℝ) ≤ -1)
    p.continuous.continuousOn ⟨h₁, h₂⟩
  obtain ⟨b, hb, eb⟩ := intermediate_value_Ioo' (by norm_num : (-1:ℝ) ≤ -1/10)
    p.continuous.continuousOn ⟨h₃, h₂⟩
  obtain ⟨c, hc, ec⟩ := intermediate_value_Ioo (by norm_num : (-1/10:ℝ) ≤ 0)
    p.continuous.continuousOn ⟨h₃, h₄⟩
  have hab := ha.2.trans hb.1
  have hbc := hb.2.trans hc.1
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot a from ea)
  simp [sub_eq_zero, hab.ne', (hab.trans hbc).ne'] at eb ec
  obtain ⟨s, rfl⟩ := dvd_iff_isRoot.mpr (show q.IsRoot b from eb)
  simp [sub_eq_zero, hbc.ne'] at ec
  obtain ⟨u, rfl⟩ := dvd_iff_isRoot.mpr (show s.IsRoot c from ec)
  by_cases hu : u = 0
  · simp [hu]
  simp [natDegree_mul, hu, X_sub_C_ne_zero] at hp
  exact (Splits.X_sub_C a).mul ((Splits.X_sub_C b).mul
    ((Splits.X_sub_C c).mul (Splits.of_natDegree_le_one (by omega))))

theorem two_row_three_letter_splits (x y z : ℝ) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) : (numerator4 x y z).Splits := by
  apply split_quartic
  · have bound (e d c b a : ℝ) :
        (C e + C d*X + C c*X^2 + C b*X^3 + C a*X^4).natDegree ≤ 4 := by compute_degree
    apply bound
  all_goals simp [numerator4, count4]
  all_goals try apply neg_pos.mp
  all_goals ring_nf
  all_goals positivity

#print axioms two_row_three_letter_splits
end SkewSchur
