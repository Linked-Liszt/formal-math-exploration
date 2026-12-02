import Mathlib

namespace EhrhartDilates
open PowerSeries

/-- A finite geometric sum, specified by its coefficients. -/
noncomputable def geom (m : ℕ) (sign : ℤ) : PowerSeries ℤ :=
  mk fun j => if j < m then sign ^ j else 0

private def Dominates (a b : PowerSeries ℤ) : Prop :=
  ∀ j, |coeff j b| ≤ coeff j a

private theorem mul_bound {a b c d : PowerSeries ℤ}
    (hab : Dominates a b) (hcd : Dominates c d) : Dominates (a*c) (b*d) := by
  intro j
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro ij _
  rw [abs_mul]
  exact mul_le_mul (hab ij.1) (hcd ij.2) (abs_nonneg _) ((abs_nonneg _).trans (hab _))

private theorem pow_bound {a b : PowerSeries ℤ} (h : Dominates a b) (k : ℕ) :
    Dominates (a^k) (b^k) := by
  induction k with
  | zero =>
    intro j
    simp only [pow_zero, coeff_one]
    split <;> decide
  | succ k ih =>
    simpa only [pow_succ] using mul_bound ih h

private theorem geom_bound (m : ℕ) (s : ℤ) (hs : |s| = 1) :
    Dominates (geom m 1) (geom m s) := by
  intro j
  simp only [geom, coeff_mk, one_pow]
  split <;> simp [abs_pow, hs]

/-- The two hypotheses on the dilated series are the extracted product
identities. Oddness is needed to derive the signed identity from counts. -/
theorem dilated_bound (a b am bm : PowerSeries ℤ) (m p q : ℕ)
    (base : ∀ j, |coeff j b| ≤ coeff j a)
    (total : ∀ j, coeff j am = coeff (m*j) (a * geom m 1 ^ (p+q)))
    (fixed : ∀ j, coeff j bm =
      coeff (m*j) (b * geom m 1 ^ p * geom m (-1) ^ q)) :
    ∀ j, |coeff j bm| ≤ coeff j am := by
  intro j
  rw [total, fixed, pow_add, ← mul_assoc]
  exact mul_bound (mul_bound base (pow_bound (geom_bound m 1 (by decide)) p))
    (pow_bound (geom_bound m (-1) (by decide)) q) (m*j)

#print axioms dilated_bound
end EhrhartDilates
