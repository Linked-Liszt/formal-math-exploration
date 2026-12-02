import Mathlib

/-! Sufficient condition in inverse-detector-DFT coordinates, for arbitrary cyclic
size and selected positions. The rank conditions are on the probe alone. -/
namespace ScanCriterion
open scoped ComplexConjugate BigOperators
variable {n : ℕ} [NeZero n]
abbrev Site (n : ℕ) := ZMod n

def lag (w : Site n → ℂ) (s d : Site n) (v : Site n → ℂ) : ℂ :=
  ∑ j, conj (w (j+d-s)) * w (j-s) * v j

def productLag (x : Site n → ℂ) (d j : Site n) : ℂ := x (j+d) * conj (x j)

/-- Off-zero lag matrices have full column rank; the energy matrix has
no kernel vector supported on at most two coordinates. -/
theorem lag_phase_retrieval (w : Site n → ℂ) (T : Set (Site n))
    (off : ∀ d ≠ 0, ∀ v, (∀ s ∈ T, lag w s d v = 0) → v = 0)
    (energy : ∀ v : Site n → ℂ, Fintype.card {i // v i ≠ 0} ≤ 2 →
      (∀ s ∈ T, lag w s 0 v = 0) → v = 0)
    (x y : Site n → ℂ)
    (data : ∀ s ∈ T, ∀ d, lag w s d (productLag x d) = lag w s d (productLag y d)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ j, x j = c * y j := by
  classical
  let H : Matrix (Site n) (Site n) ℂ := fun i j => x i * conj (x j) - y i * conj (y j)
  have hl (d s : Site n) (hs : s ∈ T) : lag w s d (fun j => H (j+d) j) = 0 := by
    simpa [lag, H, productLag, mul_sub, Finset.sum_sub_distrib] using sub_eq_zero.mpr (data s hs d)
  have hdiag : H = Matrix.diagonal (fun j => H j j) := by
    ext i j
    by_cases h : i = j
    · subst i; simp
    · have hd := off (i-j) (sub_ne_zero.mpr h) _ (hl (i-j))
      have hv := congrFun hd j
      simpa [Matrix.diagonal_apply_ne _ h, add_comm j] using hv
  let A : Matrix (Site n) (Fin 2) ℂ := fun i => ![x i, y i]
  let B : Matrix (Fin 2) (Site n) ℂ := fun i j => ![conj (x j), -conj (y j)] i
  have fact : H = A * B := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change x i * conj (x j) - y i * conj (y j) = x i * conj (x j) + y i * (-conj (y j))
    ring
  have hr : H.rank ≤ 2 := by
    rw [fact]
    simpa using (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rw [hdiag, Matrix.rank_diagonal] at hr
  have hz := energy (fun j => H j j) hr (by simpa using hl 0)
  have eq (i j : Site n) : x i * conj (x j) = y i * conj (y j) := by
    apply sub_eq_zero.mp
    change H i j = 0
    conv_lhs => rw [hdiag, hz]
    simp
  have norms (i : Site n) : ‖x i‖ = ‖y i‖ := by
    have hd := eq i i
    rw [Complex.mul_conj, Complex.mul_conj, Complex.ofReal_inj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hd
    nlinarith [norm_nonneg (x i), norm_nonneg (y i)]
  by_cases h0 : ∀ j, x j = 0
  · refine ⟨1, norm_one, fun j => ?_⟩
    have hj := (norms j).symm
    simp [h0] at hj
    simp [h0, hj]
  · push Not at h0
    obtain ⟨j, hj⟩ := h0
    have hc : conj (x j) ≠ 0 := by simpa using hj
    refine ⟨conj (y j) / conj (x j), ?_, fun i => ?_⟩
    · rw [norm_div, RCLike.norm_conj, RCLike.norm_conj, ← norms]
      exact div_self (norm_ne_zero_iff.mpr hj)
    · field_simp [hc]
      linear_combination eq i j

#print axioms lag_phase_retrieval

private def exitWave (w x : Site n → ℂ) (s j : Site n) := x j * conj (w (j-s))

private theorem lag_eq_corr (w x : Site n → ℂ) (s d : Site n) :
    lag w s d (productLag x d) =
      ∑ j, exitWave w x s (j+d) * conj (exitWave w x s j) := by
  apply Finset.sum_congr rfl
  intro j _
  simp [exitWave, productLag]
  ring

/-- The reflected-probe partners agree on every lag for every scan in the
selected coset. The function a may be any function invariant under scan differences. -/
theorem reflected_probe (w a : Site n → ℂ) (b s t d : Site n)
    (period : ∀ j, a (j+(s-t)) = a j) :
    lag w s d (productLag (fun j => conj (a (b+t-j)) * w (b-j)) d) =
    lag w s d (productLag (fun j => a j * w (b-j)) d) := by
  rw [lag_eq_corr, lag_eq_corr]
  let x := fun j => a j * w (b-j)
  let y := fun j => conj (a (b+t-j)) * w (b-j)
  have twin (j : Site n) : exitWave w y s j = conj (exitWave w x s (b+s-j)) := by
    have hp : a (b+s-j) = a (b+t-j) := by
      convert period (b+t-j) using 2
      abel
    simp only [exitWave, x, y, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, hp]
    have hi : b - (b+s-j) = j-s := by abel
    have hj : b+s-j-s = b-j := by abel
    rw [hi, hj]
    ring
  change (∑ j, exitWave w y s (j+d) * conj (exitWave w y s j)) = _
  apply Fintype.sum_equiv (Equiv.subLeft (b+s-d))
  intro j
  simp only [twin, Equiv.subLeft_apply, RingHomCompTriple.comp_apply, RingHom.id_apply]
  change conj (exitWave w x s (b+s-(j+d))) * exitWave w x s (b+s-j) =
    exitWave w x s (b+s-d-j+d) * conj (exitWave w x s (b+s-d-j))
  rw [show b+s-d-j+d = b+s-j by abel, show b+s-(j+d) = b+s-d-j by abel, mul_comm]

#print axioms reflected_probe

/-- The two endpoint autocorrelations from opposite scans separate a complex product. -/
theorem endpoint_quadratures {c z v : ℂ} (ha : c.re ≠ 0) (hb : c.im ≠ 0)
    (h : (c*z).re = (c*v).re) (k : (c*conj z).re = (c*conj v).re) : z = v := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h k
  apply Complex.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show c.re * (z.re-v.re) = 0 by linarith)).resolve_left ha
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show c.im * (z.im-v.im) = 0 by linarith)).resolve_left hb

#print axioms endpoint_quadratures
end ScanCriterion
