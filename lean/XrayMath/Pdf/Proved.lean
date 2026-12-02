import XrayMath.Pdf.Statement
import XrayMath.Pdf.Bravais
import XrayMath.Pdf.FixedRigidity

namespace XrayMath.Pdf

theorem twoSite_rigidity_proved (b c : Cell) (v w : Plane)
    (hv : (2 : ℤ) • v ∉ lattice b) (hw : (2 : ℤ) • w ∉ lattice c)
    (h : ∀ t : ℝ, 0 ≤ t → count b v t = count c w t) :
    ∃ f : Plane ≃ᵢ Plane, f '' pattern b v = pattern c w :=
  twoSite_rigidity_of_reciprocalRigidity reciprocalRigidity_proved b c v w hv hw h

theorem twoSite_ne_bravais_proved (b c : Cell) (v : Plane) (hv : (2 : ℤ) • v ∉ lattice b) :
    ∃ t : ℝ, 0 ≤ t ∧ count b v t ≠ Nat.card (shell c 0 t) :=
  twoSite_ne_bravais_of_reciprocalExclusion bravaisReciprocalExclusion_proved b c v hv

/-- The proved theorems are exactly the targets stated in `Statement.lean`. -/
theorem targets_hold : twoSite_rigidity ∧ twoSite_ne_bravais :=
  ⟨twoSite_rigidity_proved, twoSite_ne_bravais_proved⟩

#print axioms twoSite_rigidity_proved
#print axioms twoSite_ne_bravais_proved
#print axioms targets_hold
end XrayMath.Pdf
