import Mathlib

namespace XrayMath.Laue
noncomputable section
open Module
abbrev I := Fin 3
abbrev Vec := I → ℝ
abbrev End3 := Vec →ₗ[ℝ] Vec
abbrev castIndex (h : I → ℤ) : Vec := fun j => (h j : ℝ)

/-- Lattice coordinates absorb the reference basis. The zero multiple is allowed. -/
def solutions (H : Set Vec) (A : Vec ≃ₗ[ℝ] Vec) : Submodule ℝ End3 where
  carrier := {X | ∀ v ∈ H, ∃ s : ℝ, X v = s • A v}
  zero_mem' := by intro v _; exact ⟨0, by simp⟩
  add_mem' := by
    intro X Y hx hy v hv
    obtain ⟨s,hs⟩ := hx v hv
    obtain ⟨t,ht⟩ := hy v hv
    exact ⟨s+t, by simp [hs,ht,add_smul]⟩
  smul_mem' := by
    intro c X hx v hv
    obtain ⟨s,hs⟩ := hx v hv
    exact ⟨c*s, by simp [hs,mul_smul]⟩

def HasFrame (H : Set Vec) : Prop :=
  ∃ b : Basis I ℝ Vec, (∀ i, b i ∈ H) ∧ ∃ v ∈ H, ∀ i, b.repr v i ≠ 0

def FrameTarget : Prop := ∀ H A, HasFrame H →
  solutions H A = Submodule.span ℝ {A.toLinearMap}

def ConverseTarget : Prop := ∀ H A, ¬ HasFrame H → 2 ≤ finrank ℝ (solutions H A)

/-- In an extended spot basis, used columns are observed basis points,
and all spots have zero coordinates outside those columns. -/
def Adapted (H : Set Vec) (b : Basis I ℝ Vec) (U : Finset I) : Prop :=
  (∀ i ∈ U, b i ∈ H) ∧ ∀ v ∈ H, ∀ i ∉ U, b.repr v i = 0

def components (H : Set Vec) (b : Basis I ℝ Vec) (U : Finset I) :=
  Quot (fun i j : ↥U => ∃ v ∈ H, b.repr v i ≠ 0 ∧ b.repr v j ≠ 0)

def DimensionTarget : Prop := ∀ H A b U, Adapted H b U →
  finrank ℝ (solutions H A) = Nat.card (components H b U) + 3 * (3 - U.card)

def RationalFrameTarget : Prop := ∀ (H : Set (I → ℤ)) (M : Matrix I I ℝ),
  M.det ≠ 0 → HasFrame (castIndex '' H) →
  (∀ h ∈ H, ∃ k : I → ℤ, ∃ s : ℝ, M.mulVec (castIndex h) = s • castIndex k) →
  ∃ c : ℝ, ∃ Q : Matrix I I ℚ, M = c • Q.map (Rat.castHom ℝ)

def CubicTarget : Prop := ∀ (M : Matrix I I ℝ), M.transpose * M = 1 → M.det = 1 →
  (∃ c : ℝ, ∃ Q : Matrix I I ℚ, M = c • Q.map (Rat.castHom ℝ)) →
  ∃ Q : Matrix I I ℚ, M = Q.map (Rat.castHom ℝ)

/-- With primitive index p, d is the measured length divided by |A₀ p|.
A positive scale s and order n give normalized length n*s. -/
def HarmonicTarget : Prop := ∀ d s : ℝ, 0 < d →
  ((∃ n : ℕ, 0 < n ∧ (n : ℝ) * s = d) ↔ ∃ n : ℕ, 0 < n ∧ s = d / n)

/-- A closed prior interval [a,b] and an order ceiling N. -/
def WindowTarget : Prop := ∀ (d a b : ℝ) (N m n : ℕ), 0 < d → 0 < a →
  b * N < a * (N + 1) → 0 < m → m ≤ N → 0 < n → n ≤ N →
  d / m ∈ Set.Icc a b → d / n ∈ Set.Icc a b → m = n
end
end XrayMath.Laue
