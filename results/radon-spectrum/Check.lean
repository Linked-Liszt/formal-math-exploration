import Mathlib

namespace RadonSpectrum

/-- Recover the two squared eigenvalues of a self-crossing from its trace,
second moment, and the ratio of the two constituent degrees. -/
theorem rankOneMoments (t h x y : ℝ) (ht : 0 < t)
    (first : x + t * y = 0)
    (second : x^2 + t * y^2 = (1+t)*h) :
    x^2 = t*h ∧ t*y^2 = h := by
  have hx : x = -(t*y) := by linarith
  rw [hx] at second ⊢
  have hp : (1+t)*(t*y^2-h) = 0 := by nlinarith only [second]
  have hy : t*y^2 = h :=
    sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (by linarith))
  exact ⟨by rw [← hy]; ring, hy⟩

/-- Trace identity for the transposition class in the determinant computation.
The scalar action of the class sum (the content theorem) is a hypothesis. -/
theorem classSumTrace {m D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ)
    (S : Finset (Fin m) → Matrix (Fin D) (Fin D) ℂ) (κ : ℂ)
    (conj : ∀ t ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
      ∃ u : (Matrix (Fin D) (Fin D) ℂ)ˣ, S t = (u : Matrix (Fin D) (Fin D) ℂ) * A * (↑u⁻¹ : Matrix (Fin D) (Fin D) ℂ))
    (scalar : ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, S t = κ • 1) :
    (m.choose 2 : ℂ) * A.trace = κ * D := by
  have htr := congrArg Matrix.trace scalar
  rw [Matrix.trace_sum] at htr
  have same : ∀ t ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
      (S t).trace = A.trace := by
    intro t ht
    obtain ⟨u, hu⟩ := conj t ht
    rw [hu, Matrix.trace_units_conj]
  rw [Finset.sum_congr rfl same] at htr
  simpa [Finset.card_powersetCard, nsmul_eq_mul] using htr

#print axioms rankOneMoments
#print axioms classSumTrace

end RadonSpectrum
