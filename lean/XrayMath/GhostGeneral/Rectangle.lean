import XrayMath.GhostGeneral.Statement

namespace XrayMath.GhostGeneral
noncomputable section

theorem binomialLoss_le (k : ℕ) : binomialLoss k ≤ Nat.log 2 k := by
  apply Finset.sup_le
  intro i hi
  rw [multiplicity_choose (p:=2) (show i ≤ k by simpa using hi) (Nat.lt_succ_self (Nat.log 2 k))]
  exact Finset.card_filter_le .. |>.trans_eq (by simp)

theorem sum_ranks_rectangle (k u : ℕ) (hu : 2*u ≤ k) :
    ∑ d ∈ Finset.range (k+1), min (min (d+1) (k-d+1)) (u+1) = (u+1)*(k+1-u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have eq (d : ℕ) : min (min (d+1) (k-d+1)) (u+1+1) =
        min (min (d+1) (k-d+1)) (u+1) +
          (if u+1 ≤ d ∧ d ≤ k-(u+1) then 1 else 0) := by split <;> omega
    simp_rw [eq,Finset.sum_add_distrib]
    rw [ih (by omega),Finset.sum_boole]
    have inter : ((Finset.range (k+1)).filter (fun d => u+1 ≤ d ∧ d ≤ k-(u+1))) =
        Finset.Icc (u+1) (k-(u+1)) := by ext; simp; omega
    rw [inter,Nat.card_Icc]
    have e : k+1-u = (k+1-(u+1))+1 := by omega
    rw [e,Nat.mul_add,Nat.mul_one]
    rw [Nat.add_mul (u+1) 1,one_mul]
    simp only [Nat.cast_id]
    omega

theorem size_of_rank_bounds {m k n : ℕ} (hm : 2 ≤ m) (mk : m ≤ k) (kn : k ≤ n)
    (length : ∑ d ∈ Finset.range (k+1),
      min (min (d+1) (k-d+1)) (1 + ((m+2)/3-2*binomialLoss k)) ≤ 2*n) :
    (allowance m+1)*(m+1-allowance m) ≤ 2*n := by
  let u := allowance m
  have hu : 2*u ≤ m := by dsimp [u,allowance]; omega
  by_cases hk : k ≤ m^2
  · have loss := (binomialLoss_le k).trans (Nat.log_monotone (b:=2) hk)
    have rect := sum_ranks_rectangle k u (by omega)
    calc
      _ ≤ (u+1)*(k+1-u) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := rect.symm
      _ ≤ _ := (Finset.sum_le_sum (s:=Finset.range (k+1)) (fun d _ =>
        min_le_min_left (min (d+1) (k-d+1)) (show u+1 ≤ 1+((m+2)/3-2*binomialLoss k) by
          dsimp [u,allowance]; omega))).trans length
  · by_cases hz : u = 0
    · change (u+1)*(m+1-u) ≤ _
      rw [hz]; simp; omega
    · calc
        _ ≤ m*m := Nat.mul_le_mul (by change u+1 ≤ m; omega) (by change m+1-u ≤ m; omega)
        _ ≤ 2*n := by rw [← pow_two]; omega

#print axioms size_of_rank_bounds
end
end XrayMath.GhostGeneral
