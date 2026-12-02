import XrayMath.Ghost.Moments

namespace XrayMath.Ghost
open Polynomial
noncomputable section

abbrev PlanePoly := MvPolynomial (Fin 2) ℚ

def atSite (q : PlanePoly) (p : Point) : ℚ :=
  MvPolynomial.eval ![(p.1 : ℚ), (p.2 : ℚ)] q

def MatchesThrough (F G : Finset Point) (k : ℕ) : Prop :=
  ∀ q : PlanePoly, q.totalDegree ≤ k → ∑ p ∈ F, atSite q p = ∑ p ∈ G, atSite q p

def mixed (F G : Finset Point) (i j : ℕ) : ℚ :=
  ∑ p ∈ F, (p.1 : ℚ)^i * (p.2 : ℚ)^j - ∑ p ∈ G, (p.1 : ℚ)^i * (p.2 : ℚ)^j

private theorem coeff_linear_power (x y : ℚ) (k i : ℕ) :
    ((C x * X + C y)^k).coeff i = k.choose i * (x^i * y^(k-i)) := by
  rw [add_pow, finsetSum_coeff]
  simp only [mul_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    simp only [Finset.mem_range, not_lt] at h
    simp [Nat.choose_eq_zero_of_lt (show k < i by omega)]

theorem coeff_moment (F G : Finset Point) (k i : ℕ) :
    (moment F G k (X : ℚ[X]) 1).coeff i = k.choose i * mixed F G i (k-i) := by
  have hp (p : Point) : pairing p (X : ℚ[X]) 1 = C (p.1 : ℚ) * X + C (p.2 : ℚ) := by
    simp [pairing]
  simp only [moment, coeff_sub, finsetSum_coeff, hp, coeff_linear_power, mixed,
    mul_sub, Finset.mul_sum]

theorem matches_of_forms {F G : Finset Point} {n : ℕ}
    (h : ∀ k ≤ n, moment F G k (X : ℚ[X]) 1 = 0) : MatchesThrough F G n := by
  have hm (i j : ℕ) (hij : i+j ≤ n) : mixed F G i j = 0 := by
    have e := coeff_moment F G (i+j) i
    rw [h _ hij, coeff_zero, Nat.add_sub_cancel_left] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (by exact_mod_cast
      (Nat.choose_pos (show i ≤ i+j by omega)).ne')
  intro q hq
  classical
  have eval (p : Point) : atSite q p =
      ∑ d ∈ q.support, q.coeff d * ((p.1 : ℚ) ^ d 0 * (p.2 : ℚ) ^ d 1) := by
    simp [atSite, MvPolynomial.eval_eq', Fin.prod_univ_two]
  simp_rw [eval]
  rw [Finset.sum_comm, Finset.sum_comm (s := G)]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  apply sub_eq_zero.mp (hm (d 0) (d 1) ?_)
  have ht := (MvPolynomial.le_totalDegree hd).trans hq
  simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using ht

theorem matches_six {D : SevenDirections} {F G : Finset Point} (hd : Nonparallel D)
    (hx : EqualXRays D F G) : MatchesThrough F G 6 :=
  matches_of_forms fun _ hk => moment_low hd hx hk _ _

theorem cubic_transfer {F G : Finset Point} (h : MatchesThrough F G 6)
    {q : PlanePoly} (hq : q.totalDegree ≤ 3) (hf : ∀ p ∈ F, atSite q p = 0) :
    ∀ p ∈ G, atSite q p = 0 := by
  have he := h (q^2) ((MvPolynomial.totalDegree_pow q 2).trans (by omega))
  simp only [atSite, map_pow] at he
  change ∑ p ∈ F, atSite q p ^ 2 = ∑ p ∈ G, atSite q p ^ 2 at he
  rw [Finset.sum_eq_zero (fun p hp => by rw [hf p hp]; norm_num)] at he
  intro p hp
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (atSite q i))).mp he.symm p hp
  exact (sq_eq_zero_iff.mp this)

#print axioms coeff_moment
#print axioms matches_six
#print axioms cubic_transfer
end
end XrayMath.Ghost
