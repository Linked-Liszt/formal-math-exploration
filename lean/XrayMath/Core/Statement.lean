import Mathlib

namespace XrayMath.Core
noncomputable section
open Matrix
open scoped Matrix

/-- Matrices act on column arrays; energy uses counting measure. -/
abbrev measure {I J K : Type*} [Fintype I] [Semiring K] (A : Matrix J I K) := A.mulVec
def energy {I : Type*} [Fintype I] (x : I → ℂ) := ∑ i, ‖x i‖ ^ 2

section Mask
variable {I : Type*} [Fintype I] [DecidableEq I] (M : I → Prop) [DecidablePred M]

def crop (x : I → ℂ) (i : Subtype M) := x i
def extend (y : Subtype M → ℂ) (i : I) := if h : M i then y ⟨i,h⟩ else 0

def MaskLaws : Prop :=
  (∀ y, crop M (extend M y) = y) ∧
  (∀ x i, extend M (crop M x) i = if M i then x i else 0) ∧
  (∀ x y, (∑ i, star (x i) * extend M y i) = ∑ i, star (crop M x i) * y i) ∧
  (∀ x, energy x = energy (crop M x) + energy (crop (fun i => ¬ M i) x))
end Mask

section Fourier
variable {G : Type*} [Fintype G] [AddCommGroup G]
def scale (G : Type*) [Fintype G] : ℂ := (Real.sqrt (Fintype.card G) : ℝ)
def fourier : Matrix (AddChar G ℂ) G ℂ := fun χ x => χ (-x) / scale G
def correlation (x : G → ℂ) (d : G) := ∑ n, x n * star (x (n-d))

def FourierLaws [DecidableEq G] [DecidableEq (AddChar G ℂ)] : Prop :=
  let F := fourier (G := G)
  Fᴴ * F = 1 ∧ F * Fᴴ = 1 ∧
  (∀ x, energy (F *ᵥ x) = energy x) ∧
  (∀ x χ, (F *ᵥ correlation x) χ = scale G * (‖(F *ᵥ x) χ‖ ^ 2 : ℝ))
end Fourier

section Gain
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ E] [FiniteDimensional ℂ H]

/-- Take E to be the allowed subspace. z is the reconstruction error; its fitted
data are the orthogonal projection of the noise onto the measurement range. -/
def LeastSquaresGain (A : E →ₗ[ℂ] H) (s : ℝ) : Prop :=
  (∀ z, s^2 * ‖z‖^2 ≤ (inner ℂ z (A.adjoint (A z))).re) →
  ∀ z e, A z = (LinearMap.range A).starProjection e → ‖z‖ ≤ ‖e‖ / s

def GainAttained (A : E →ₗ[ℂ] H) (s : ℝ) (v : E) : Prop :=
  ‖v‖ = 1 → ‖A v‖ = s → ∃ e, e ≠ 0 ∧ A v = (LinearMap.range A).starProjection e ∧ ‖v‖ = ‖e‖ / s
end Gain
end
end XrayMath.Core
