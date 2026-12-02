import XrayMath.Pdf.Reciprocal
import XrayMath.Pdf.ShellTransform

namespace XrayMath.Pdf

theorem twoSite_rigidity_of_reciprocalRigidity (rigidity : ReciprocalRigidity)
    (b c : Cell) (v w : Plane) (hv : (2 : ℤ) • v ∉ lattice b) (hw : (2 : ℤ) • w ∉ lattice c)
    (h : ∀ t : ℝ, 0 ≤ t → count b v t = count c w t) :
    ∃ f : Plane ≃ᵢ Plane, f '' pattern b v = pattern c w := by
  obtain ⟨ha, hW⟩ := area_weight_of_counts b c v w h
  exact pattern_isometry_of_match (rigidity b c v w hv hw ha hW)

/-- A Bravais lattice of half the cell area cannot reproduce every reciprocal weight.
Its two-site normalization is twice its reciprocal shell cardinality, i.e. weight c 0. -/
def BravaisReciprocalExclusion : Prop :=
  ∀ (b c : Cell) (v : Plane), (2 : ℤ) • v ∉ lattice b → cellArea b = 2 * cellArea c →
    ¬ ∀ t, weight b v t = weight c 0 t

theorem twoSite_ne_bravais_of_reciprocalExclusion (exclusion : BravaisReciprocalExclusion)
    (b c : Cell) (v : Plane) (hv : (2 : ℤ) • v ∉ lattice b) :
    ∃ t : ℝ, 0 ≤ t ∧ count b v t ≠ Nat.card (shell c 0 t) := by
  by_contra! h
  obtain ⟨ha,hW⟩ := bravais_weights_of_counts b c v h
  exact exclusion b c v hv ha hW

#print axioms twoSite_rigidity_of_reciprocalRigidity
#print axioms twoSite_ne_bravais_of_reciprocalExclusion
end XrayMath.Pdf
