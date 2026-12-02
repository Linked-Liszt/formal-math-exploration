import Mathlib

open Polynomial ComplexConjugate
namespace QuadraticCounts

/-- The dimension-independent obstruction after inverting the measurement rows.
The real coefficient inner product is in the ordinary Euclidean metric. -/
theorem polynomial_graph_kernel (k : ℕ) (p q : ℂ[X])
    (h : p * q = C ((k : ℂ) *
      ((∑ j ∈ Finset.range k, (p.coeff j * conj (q.coeff j)).re : ℝ) : ℂ)) * X) :
    p = 0 ∨ q = 0 := by
  by_contra! hn
  let s : ℂ := k * ((∑ j ∈ Finset.range k,
    (p.coeff j * conj (q.coeff j)).re : ℝ) : ℂ)
  change p * q = C s * X at h
  have hs : s ≠ 0 := by
    intro hz
    simp [hz, hn.1, hn.2] at h
  have hd := congrArg Polynomial.natDegree h
  rw [natDegree_mul hn.1 hn.2, natDegree_C_mul_X s hs] at hd
  have h0 := congrArg (fun f : ℂ[X] => f.coeff 0) h
  simp [mul_coeff_zero] at h0
  have van (j : ℕ) : (p.coeff j * conj (q.coeff j)).re = 0 := by
    by_cases hj : j = 0
    · subst j
      rcases h0 with h0 | h0 <;> simp [h0]
    · have hj' : 0 < j := Nat.pos_of_ne_zero hj
      rcases (show p.natDegree = 0 ∨ q.natDegree = 0 by omega) with hp | hq
      · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j by omega)]
        simp
      · rw [coeff_eq_zero_of_natDegree_lt (show q.natDegree < j by omega)]
        simp
  exact hs (by simp [s, van])

#print axioms polynomial_graph_kernel

/-- Polynomial recovered by linear inversion of the projection energies.
The coefficient pairing sums the k real and imaginary channel powers. -/
noncomputable def encodedSquare (k : ℕ) (p : ℂ[X]) : ℂ[X] :=
  p^2 - C ((k : ℂ) *
    ((∑ j ∈ Finset.range k, Complex.normSq (p.coeff j) : ℝ) : ℂ)) * X

theorem encodedSquare_injective_mod_sign (k : ℕ) (p q : ℂ[X])
    (h : encodedSquare k p = encodedSquare k q) : p = q ∨ p = -q := by
  have innerEq (j : ℕ) :
      (((p-q).coeff j) * conj ((p+q).coeff j)).re =
      Complex.normSq (p.coeff j) - Complex.normSq (q.coeff j) := by
    simp [Complex.normSq_apply, Complex.mul_re]
    ring
  have hkernel := polynomial_graph_kernel k (p-q) (p+q)
  have hz : p-q = 0 ∨ p+q = 0 := by
    apply hkernel
    simp_rw [innerEq]
    rw [Finset.sum_sub_distrib, Complex.ofReal_sub, mul_sub, map_sub, sub_mul]
    unfold encodedSquare at h
    linear_combination h
  exact hz.imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

#print axioms encodedSquare_injective_mod_sign

/-- Scalar core of the two-qubit Clifford certificate. The characteristic polynomial
is ((t-a)^2-r)^2, with r a sum of squares. A pure-state difference has
zero determinant and nonpositive second elementary symmetric function. -/
theorem scalar_clifford_kernel (a b c d e f : ℝ)
    (detzero : (a^2 - (b^2+c^2+d^2+e^2+f^2))^2 = 0)
    (inertia : 6*a^2 - 2*(b^2+c^2+d^2+e^2+f^2) ≤ 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have h : a^2 - (b^2+c^2+d^2+e^2+f^2) = 0 := by nlinarith [sq_nonneg (a^2 - (b^2+c^2+d^2+e^2+f^2))]
  have ha : a = 0 := by nlinarith [sq_nonneg a]
  subst a
  have hb := sq_nonneg b
  have hc := sq_nonneg c
  have hd := sq_nonneg d
  have he := sq_nonneg e
  have hf := sq_nonneg f
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

#print axioms scalar_clifford_kernel
end QuadraticCounts
