import XrayMath.GhostGeneral.Statement

namespace XrayMath.GhostGeneral
open MvPolynomial
noncomputable section

/-- The first n power sums determine the product of n elements. Different
finite index types allow the two colours to be indexed by their actual sites. -/
theorem product_of_powers {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {α β : Type*} [Fintype α] [Fintype β] (f : α → R) (g : β → R)
    (cards : Fintype.card α = Fintype.card β)
    (sums : ∀ k ≤ Fintype.card α, ∑ i, f i ^ k = ∑ j, g j ^ k) :
    ∏ i, f i = ∏ j, g j := by
  classical
  have elem (k : ℕ) (hk : k ≤ Fintype.card α) :
      eval f (esymm α R k) = eval g (esymm β R k) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | pos
      · simp [esymm_zero]
      have a := congrArg (eval f) (mul_esymm_eq_sum α R k)
      have b := congrArg (eval g) (mul_esymm_eq_sum β R k)
      simp only [map_mul,map_natCast,map_pow,map_neg,map_one,map_sum,psum,eval_X] at a b
      apply mul_left_cancel₀ (show (k : R) ≠ 0 by exact_mod_cast pos.ne')
      rw [a,b]
      congr 1
      apply Finset.sum_congr rfl
      rintro ⟨u,v⟩ mem
      have := Finset.mem_filter.mp mem
      have e : u+v=k := Finset.HasAntidiagonal.mem_antidiagonal.mp this.1
      have lt : u < k := this.2
      simp only [ih u lt (by omega),sums v (by omega)]
  have h := elem _ le_rfl
  conv_rhs at h => rw [cards]
  simpa [esymm,← Finset.card_univ] using h

#print axioms product_of_powers
end
end XrayMath.GhostGeneral
