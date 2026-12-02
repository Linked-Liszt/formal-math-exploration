import XrayMath.Core.Statement

namespace XrayMath.Beamstop
noncomputable section
open Matrix XrayMath.Core
open scoped Matrix
variable {G K : Type*} [AddCommGroup G] [Fintype G] [Fintype K] [DecidableEq G] [DecidableEq K]
/-- k labels detector frequencies in the chosen coordinate convention. D is the
lag support S − S. B may include arbitrary gaps as well as a central stop. -/
def block (k : K → AddChar G ℂ) (D : Finset G) (B : Finset K) : Matrix B D ℂ :=
  fourier.submatrix (fun i => k i.val) Subtype.val

def Complement (k : K ≃ AddChar G ℂ) (D : Finset G) (B : Finset K) : Prop :=
  let A := block k D Bᶜ
  let T := block k D B
  Aᴴ * A = 1 - Tᴴ * T ∧ (∀ z, A *ᵥ z = 0 ↔ (Tᴴ * T) *ᵥ z = z)

def Recovery (k : K ≃ AddChar G ℂ) (D : Finset G) (B : Finset K) (s : ℝ) : Prop :=
  let A := (block k D Bᶜ).toEuclideanLin
  let T := (block k D B).toEuclideanLin.toContinuousLinearMap
  -- Variational characterization of the smallest singular value.
  (∀ x, s * ‖x‖ ≤ ‖A x‖) → (∃ v, ‖v‖ = 1 ∧ ‖A v‖ = s) →
    (∀ z e, A z = A.range.starProjection e →
      ‖z‖ ≤ ‖e‖ / s ∧ ‖T z‖ ≤ ‖T‖ * ‖e‖ / s) ∧
    (∃ z e, e ≠ 0 ∧ A z = A.range.starProjection e ∧
      ‖z‖ = ‖e‖ / s ∧ ‖T z‖ = ‖T‖ * ‖e‖ / s)

def SingleLag (k : K ≃ AddChar G ℂ) (B : Finset K) : Prop :=
  ∀ x, energy (block k {0} B *ᵥ x) = B.card / (Fintype.card G : ℝ) * energy x

def FractionBound (k : K → AddChar G ℂ) (D : Finset G) (B : Finset K) : Prop :=
  ∀ x, energy (block k D B *ᵥ x) ≤ (B.card * D.card / (Fintype.card G : ℝ)) * energy x

/-- On Z/7, width-one support and centred beamstops. -/
def sevenMask (r : ℕ) : Finset (ZMod 7) := Finset.univ.filter fun j => j.val ≤ r ∨ 7-j.val ≤ r

/-- On the 16 × 16 grid, the object fits in {0,1,2}². The lag and
beamstop squares have half-width 2 and 1 in cyclic coordinates. -/
def square16 (r : ℕ) : Finset (ZMod 16 × ZMod 16) :=
  let side := Finset.univ.filter fun j : ZMod 16 => j.val ≤ r ∨ 16-j.val ≤ r
  side ×ˢ side
end
end XrayMath.Beamstop
