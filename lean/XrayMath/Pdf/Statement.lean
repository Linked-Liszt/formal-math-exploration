/-
Direct-space targets for planar two-site PDF rigidity.

Plane is the Euclidean plane. A cell is any real basis of the plane.
Its lattice consists of all integer combinations of its two vectors.
The pattern contains the lattice and a copy shifted by v. A shell lists
the original lattice sites whose shifted positions have squared norm t.
Such sites lie in a bounded ball around -v, so each shell is finite.
The per-site count adds the unshifted and shifted shell cardinalities.
An isometric equivalence is a distance-preserving bijection of the plane.

Statements only. Each placeholder records a target for a separate proof.
-/
import Mathlib

namespace XrayMath.Pdf
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Cell := Module.Basis (Fin 2) ℝ Plane

def lattice (b : Cell) : Submodule ℤ Plane := Submodule.span ℤ (Set.range b)

def pattern (b : Cell) (v : Plane) : Set Plane :=
  (lattice b : Set Plane) ∪ (fun x => x + v) '' (lattice b : Set Plane)

def shell (b : Cell) (v : Plane) (t : ℝ) : Set Plane :=
  {x | x ∈ lattice b ∧ ‖x + v‖ ^ 2 = t}

noncomputable def count (b : Cell) (v : Plane) (t : ℝ) : ℕ :=
  Nat.card (shell b 0 t) + Nat.card (shell b v t)

def twoSite_rigidity : Prop :=
    ∀ (b c : Cell) (v w : Plane) (_ : (2 : ℤ) • v ∉ lattice b) (_ : (2 : ℤ) • w ∉ lattice c) (_ : ∀ t : ℝ, 0 ≤ t → count b v t = count c w t),
    ∃ f : Plane ≃ᵢ Plane, f '' pattern b v = pattern c w

def twoSite_ne_bravais : Prop :=
    ∀ (b c : Cell) (v : Plane) (_ : (2 : ℤ) • v ∉ lattice b),
    ∃ t : ℝ, 0 ≤ t ∧ count b v t ≠ Nat.card (shell c 0 t)

end
end XrayMath.Pdf
