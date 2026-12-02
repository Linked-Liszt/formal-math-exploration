import Mathlib

abbrev H : Matrix (Fin 2) (Fin 2) ℚ := !![2/3,1/3;1/3,2/3]
abbrev B : Matrix (Fin 2) (Fin 2) ℚ := !![2,-1;-1,2]
def means := H.mulVec (fun _ => 1)

theorem variance_certificate :
    B * H = 1 ∧ means = (fun _ => 1) ∧
    (∑ i, B 0 i ^ 2 * means i) = 5 ∧ (∑ i, |B 0 i| * means i) = 3 := by
  decide +kernel

#print axioms variance_certificate
-- Equality for every nonnegative intensity vector permits testing one
-- detector at a time, including detectors whose coefficients are negative.
theorem agreement_iff {n : ℕ} (b : Fin n → ℝ) :
    (∀ y : Fin n → ℝ, (∀ i, 0 ≤ y i) →
      (∑ i, b i ^ 2 * y i) = ∑ i, |b i| * y i) ↔
    ∀ i, |b i| = 0 ∨ |b i| = 1 := by
  constructor
  · intro h i
    let y : Fin n → ℝ := fun j => if i = j then 1 else 0
    have hy : ∀ j, 0 ≤ y j := by intro j; simp [y]; split <;> norm_num
    have hi := h y hy
    simp [y, mul_ite] at hi
    have hz : |b i| * (|b i| - 1) = 0 := by
      nlinarith [sq_abs (b i)]
    rcases mul_eq_zero.mp hz with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  · intro h y _
    apply Finset.sum_congr rfl
    intro i _
    rw [← sq_abs (b i)]
    rcases h i with h0 | h1 <;> simp [*]

#print axioms agreement_iff
