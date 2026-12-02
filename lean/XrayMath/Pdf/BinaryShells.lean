module
public import Mathlib

/-! Integer coordinates, binary norm forms and oriented reciprocal shell weights. -/
@[expose] public section
namespace XrayMath.Pdf
open Real
noncomputable section

abbrev Index₂ := ℤ × ℤ

def gramForm (A B H : ℝ) (z : Index₂) : ℝ := A*z.1^2 + B*z.1*z.2 + H*z.2^2

abbrev reducedForm (B H : ℝ) := gramForm 1 B H

def Upper (z : Index₂) : Prop := 0 < z.2 ∨ z.2 = 0 ∧ 0 < z.1

def pairMass (X Y : ℝ) (z : Index₂) : ℝ := 2*(1+cos (z.1*X+z.2*Y))

theorem pairMass_nonneg (X Y : ℝ) (z : Index₂) : 0 ≤ pairMass X Y z := by
  unfold pairMass
  linarith [neg_one_le_cos (z.1*X+z.2*Y)]

def shellTerm (Q : Index₂ → ℝ) (X Y t : ℝ) (z : Index₂) : ℝ := by
  classical exact if Upper z ∧ Q z = t then pairMass X Y z else 0

def coordWeight (Q : Index₂ → ℝ) (X Y t : ℝ) := ∑ᶠ z, shellTerm Q X Y t z

theorem shellTerm_nonneg (Q : Index₂ → ℝ) (X Y t : ℝ) (z : Index₂) :
    0 ≤ shellTerm Q X Y t z := by
  classical unfold shellTerm; split_ifs <;> simp [pairMass_nonneg]

/-- A finite list may contain additional candidates or extinct vectors at a tie. -/
theorem coordWeight_eval {Q : Index₂ → ℝ} {X Y t : ℝ} (S : Finset Index₂)
    (cover : ∀ z, Upper z → Q z = t → pairMass X Y z ≠ 0 → z ∈ S) :
    coordWeight Q X Y t = ∑ z ∈ S, shellTerm Q X Y t z := by
  classical
  apply finsum_eq_sum_of_support_subset
  intro z hz
  change shellTerm Q X Y t z ≠ 0 at hz
  unfold shellTerm at hz
  split_ifs at hz with h
  · exact cover z h.1 h.2 hz
  · contradiction

/-- The vertical parameter is squared height. -/
def rowForm (a s H : ℝ) (z : Index₂) := (a*z.1+s*z.2)^2 + H*z.2^2

def FirstAtOne (Q : Index₂ → ℝ) (X Y : ℝ) : Prop :=
  ∀ z, 0 < Q z → pairMass X Y z ≠ 0 → 1 ≤ Q z

def GenuineAngles (X Y : ℝ) : Prop := sin X ≠ 0 ∨ sin Y ≠ 0

lemma two_le_sq_of_two_le {i : ℤ} (hi : 2 ≤ i) : (4:ℝ) ≤ (i:ℝ)^2 := by
  have h : (2:ℝ) ≤ i := by exact_mod_cast hi
  nlinarith [sq_nonneg ((i:ℝ)-2)]

def horizontal (z : Index₂) := z.2 = 0

/-- Horizontal generator r (extinct), row generator p (unit). -/
def pairedForm (C : ℝ) (z : Index₂) := C*(z.1+z.2/2)^2 + (1-C/4)*z.2^2

#print axioms coordWeight_eval
end
end XrayMath.Pdf
