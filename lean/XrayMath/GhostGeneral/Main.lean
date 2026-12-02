import XrayMath.GhostGeneral.Length
import XrayMath.GhostGeneral.Moments
import XrayMath.GhostGeneral.Rectangle

namespace XrayMath.GhostGeneral
open Polynomial
open Ghost (Point)
noncomputable section

private theorem enumerate (s : ℚ) (o : Point) (F G : Finset Point) :
    ∃ (p : Fin (F.card+G.card) → ℚ × ℚ) (w : Fin (F.card+G.card) → ℚ),
      ∀ j, signedForm s o F G j = powerForm p w j := by
  let e : (F ⊕ G) ≃ Fin (F.card+G.card) := Fintype.equivFinOfCardEq (by simp)
  let sites : F ⊕ G → ℚ × ℚ := Sum.elim (fun a => chart s o a.val) (fun b => chart s o b.val)
  let weights : F ⊕ G → ℚ := Sum.elim (fun _ => 1) (fun _ => -1)
  refine ⟨sites ∘ e.symm,weights ∘ e.symm,fun j => ?_⟩
  rw [powerForm,← e.sum_comp]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,Fintype.sum_sum_type,sites,weights,
    Sum.elim_inl,Sum.elim_inr,map_one,map_neg,one_mul,neg_mul,Finset.sum_neg_distrib]
  rw [Finset.sum_coe_sort F (fun a => factor (chart s o a)^j),
    Finset.sum_coe_sort G (fun a => factor (chart s o a)^j)]
  simp [signedForm,sub_eq_add_neg]

theorem moment_length {m : ℕ} (hm : 2 ≤ m) {D : Family m} {F G : Finset Point}
    (h : GhostPair D F G) : ∃ (k : ℕ) (A : ℚ[X]), k ≤ F.card ∧ A ≠ 0 ∧
      HasFactors m k A ∧ ∑ d ∈ Finset.range (k+1), (hankel (divided A k) k d).rank ≤ 2*F.card := by
  obtain ⟨s,o,k,kn,hn,factors,low⟩ := first_moment hm h
  obtain ⟨p,w,eq⟩ := enumerate s o F G
  have mixedLow (i j : ℕ) (lt : i+j < k) : mixed p w i j = 0 := by
    have z := congrArg (fun A : ℚ[X] => A.coeff i) (low _ lt)
    rw [eq,coeff_powerForm,coeff_zero,Nat.add_sub_cancel_left] at z
    exact (mul_eq_zero.mp z).resolve_left (by exact_mod_cast Nat.choose_ne_zero (by omega : i ≤ i+j))
  refine ⟨_,_,kn,hn,factors,?_⟩
  have len := length_proved _ k p w mixedLow
  have card := cards_eq h ⟨0,by omega⟩
  refine (Finset.sum_le_sum (fun d hd => ?_)).trans (len.trans (by omega))
  have dk : d ≤ k := by simpa using hd
  rw [eq]
  apply le_of_eq
  apply congrArg Matrix.rank
  ext i j
  exact divided_powerForm p w k (i.val+j.val) (by omega)

theorem main_proved : MainTarget := by
  intro m hm D F G h
  obtain ⟨k,A,kn,hn,factors,len⟩ := moment_length hm h
  apply size_of_rank_bounds hm factors.1 kn
  exact (Finset.sum_le_sum fun d hd => rank_proved m hm k A hn factors d (by simpa using hd)).trans len

#print axioms main_proved
end
end XrayMath.GhostGeneral
