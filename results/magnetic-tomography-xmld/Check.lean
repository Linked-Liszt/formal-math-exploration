import Mathlib

namespace A15

/-- Equal outer products of two real vectors give precisely the sign freedom. -/
theorem director_sign {ι : Type*} (m n : ι → ℝ)
    (h : ∀ i j, m i * m j = n i * n j) (i : ι) (hi : m i ≠ 0) :
    n = m ∨ n = -m := by
  have hh : (n i - m i) * (n i + m i) = 0 := by nlinarith [h i i]
  rcases mul_eq_zero.mp hh with hp | hm
  · left
    have e : n i = m i := by linarith
    funext j
    exact (mul_left_cancel₀ hi ((e ▸ h i j).symm))
  · right
    have e : n i = -m i := by linarith
    funext j
    change n j = -(m j)
    apply mul_left_cancel₀ hi
    nlinarith [h i j, congrArg (fun x => x * n j) e]

/-- In the k=z frame the two transverse planes are yz and span((p,q,0),z).
    The six entries are xx,xy,xz,yy,yz,zz. -/
theorem two_planes_trace {p q A B C D E F : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (tr : A+D+F=0) (yy : D=0) (yz : E=0) (zz : F=0)
    (mix : p*C+q*E=0) (diag : p^2*A+2*p*q*B+q^2*D=0) :
    A=0 ∧ B=0 ∧ C=0 ∧ D=0 ∧ E=0 ∧ F=0 := by
  subst D; subst E; subst F
  simp at tr mix diag
  subst A
  simp_all

/-- Fourier pressure multiplier after contracting equilibrium with k. -/
theorem strain_trace {K r s θ : ℂ} (hK : K ≠ 0) (hr : r ≠ 0)
    (eqm : s + K*θ*r=0) : θ = -s/(K*r) := by
  apply (eq_div_iff (mul_ne_zero hK hr)).2
  linear_combination eqm

/-- Contract the three Fourier equilibrium equations. For a real nonzero
    frequency embedded in ℂ the denominator r is its positive squared length. -/
theorem equilibrium_trace (k : Fin 3 → ℂ) (s : Matrix (Fin 3) (Fin 3) ℂ)
    (K θ : ℂ) (hK : K ≠ 0) (hr : (∑ i, k i ^ 2) ≠ 0)
    (h : ∀ i, (∑ j, s i j * k j) + K * θ * k i = 0) :
    θ = -(∑ i, k i * ∑ j, s i j * k j) / (K * ∑ i, k i ^ 2) := by
  apply strain_trace hK hr
  simp only [Fin.sum_univ_three] at h ⊢
  linear_combination k 0 * h 0 + k 1 * h 1 + k 2 * h 2

/-- Frobenius estimate in the k=z frame, valid on each real or imaginary part. -/
theorem sharp_trace_bound (a b c d e f : ℝ) (tr : a+b+c=0) :
    3*c^2 ≤ 2*(a^2+b^2+c^2+2*(d^2+e^2+f^2)) := by
  have hc : c = -(a+b) := by linarith
  rw [hc]
  nlinarith [sq_nonneg (a-b), sq_nonneg d, sq_nonneg e, sq_nonneg f]

#print axioms director_sign
#print axioms two_planes_trace
#print axioms equilibrium_trace
#print axioms strain_trace
#print axioms sharp_trace_bound
end A15
