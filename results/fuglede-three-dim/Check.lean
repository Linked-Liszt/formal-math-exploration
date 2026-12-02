import Mathlib

namespace FugledeE3

/-- The pencil count after charging every uniform plane its deficit from p. -/
theorem pencilBound (p m a k : ℤ) (h : m*p + p*a ≤ k*m + (p+1-k)*p) :
    p*a + k*(p-m) ≤ p*(p+1-m) := by linarith

theorem smallLine (m a k : ℤ) (hm : m = 8 ∨ m = 9) (hk : 6 ≤ k)
    (h : m*13 + 13*a ≤ k*m + (14-k)*13) : a ≤ 3 := by
  rcases hm with rfl | rfl <;> omega

/-- Projective line incidence excludes a degree-ten curve through the normals.
The argument takes the incidence identities and factor-line bound as hypotheses. -/
theorem tenObstruction {ι : Type*} [Fintype ι] (n : ι → ℤ) (N : ℤ)
    (h0 : Fintype.card ι = 183)
    (h1 : ∑ i, n i = 14*N)
    (h2 : ∑ i, n i ^ 2 = N^2 + 13*N)
    (hf : ∑ i, (n i - 8)*(n i - 10) ≤ 150) : False := by
  have expand : ∀ i, (n i - 8)*(n i - 10) = n i ^ 2 - 18*n i + 80 := by
    intro i
    ring
  simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, h0, h1, h2] at hf
  norm_num at hf
  nlinarith [sq_nonneg (2*N-239)]

#print axioms pencilBound
#print axioms smallLine
#print axioms tenObstruction
end FugledeE3

namespace FugledeE3
/-- The first and second line moments preclude pencil sizes all between two and five. -/
theorem sparsePencil {ι : Type*} [Fintype ι] (p N : ℤ) (hp : 13 ≤ p) (n : ι → ℤ)
    (h0 : (Fintype.card ι : ℤ) = p^2+p+1)
    (h1 : ∑ i, n i = (p+1)*N)
    (h2 : ∑ i, n i^2 = N^2+p*N)
    (hi : ∀ i, n i ≤ 5) : ∃ i, n i ≤ 1 := by
  by_contra! h
  have hsum : ∑ i, (n i-2)*(n i-5) ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (by have := h i; omega)
      (by have := hi i; omega)
  have expand : ∀ i, (n i-2)*(n i-5) = n i^2-7*n i+10 := by intro i; ring
  simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h0, h1, h2] at hsum
  nlinarith [sq_nonneg (2*N-(6*p+7)), mul_nonneg (show 0 ≤ p-13 by omega)
    (show 0 ≤ p+2 by omega)]

#print axioms sparsePencil
end FugledeE3

namespace FugledeE3
/-- For a fixed sign absorbed in b, two distinct poles have at most one crossing.
This is the upper bound on pair collisions in the five-direction argument. -/
theorem poleCollision {K : Type*} [Field K] {a b t u s r : K}
    (ha : a ≠ 0) (htu : t ≠ u)
    (hs : a*(s-u) = b*(s-t)) (hr : a*(r-u) = b*(r-t)) : s = r := by
  have prod : (a-b)*(s-r) = 0 := by linear_combination hs - hr
  rcases mul_eq_zero.mp prod with coeff | same
  · have eq : a = b := sub_eq_zero.mp coeff
    subst b
    exact False.elim (htu (by have h := mul_left_cancel₀ ha hs; linear_combination h))
  · exact sub_eq_zero.mp same

#print axioms poleCollision
end FugledeE3
