import XrayMath.GhostGeneral.Orbit

namespace XrayMath.GhostGeneral
open Polynomial
noncomputable section

theorem product_degree {m : ℕ} (v : Fin m → ℚ × ℚ) : (∏ i, factor (v i)).natDegree ≤ m := by
  apply (natDegree_prod_le ..).trans
  simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
    (g := fun _ => 1) fun i _ => (show (factor (v i)).natDegree ≤ 1 from natDegree_linear_le))

theorem rank_at_tilt {L : ℤ} (pos : 1 < L) {m k : ℕ} (hm : 2 ≤ m) {A : ℚ[X]}
    (hn : A ≠ 0) (factors : HasFactors m k A) {d : ℕ} (hd : d ≤ k) :
    ∃ a J : ℕ, (m+2)/3 ≤ a ∧ 2*a ≤ m ∧ J ≤ k ∧
      (L-1)*((a:ℤ)-J) ≤ L*binomialLoss k ∧
      (m:ℤ)-a-(k-J : ℕ) ≤ L*binomialLoss k ∧
      min (min (d+1) (k-d+1)) (min (J+1) (k-J+1)) ≤ (hankel (divided A k) k d).rank := by
  obtain ⟨mk,v,Q,deg,sep,eq⟩ := factors
  change A = (∏ i, factor (v i))*Q at eq
  obtain ⟨D,⟨T,c,ht,hc,act⟩,prim,lower,upper⟩ := balanced_chart hm v sep
  let B := T.subst k A
  let q := C (∏ i, c i) * T.subst (k-m) Q
  let u := ratPoint ∘ D
  have adeg : A.natDegree ≤ k := eq ▸ natDegree_mul_le.trans
    ((Nat.add_le_add (product_degree v) deg).trans (by omega))
  have bn : B ≠ 0 := subst_ne_zero T adeg hn ht
  have beq : B = (∏ i, factor (u i))*q := by
    have hprod := homogenize_finsetProd (s := (Finset.univ : Finset (Fin m))) (p := factor ∘ v)
      (n := fun _ => 1) (fun i _ => (show (factor (v i)).natDegree ≤ 1 from natDegree_linear_le))
    simp only [Function.comp_apply,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] at hprod
    norm_num at hprod
    unfold B Change.subst homEval
    rw [eq,show k = m+(k-m) by omega,homogenize_mul _ _ (product_degree v) deg,hprod,map_mul,map_prod]
    have scaled (i) : T.subst 1 (factor (v i)) = C (c i)*factor (u i) := by
      rw [T.subst_factor,act i]
      simp [factor,u,map_mul,mul_add,mul_assoc]
    change (∏ i, T.subst 1 (factor (v i)))*T.subst (k-m) Q = _
    simp [scaled,Finset.prod_mul_distrib,q,map_prod,mul_left_comm,mul_comm]
  have qn : q ≠ 0 := fun e => bn (by simp [beq,e])
  have qd : q.natDegree ≤ k-m := (natDegree_C_mul_le ..).trans (T.subst_deg _ _ deg)
  have un (i) : u i ≠ 0 := by
    intro e
    have x := congrArg Prod.fst e
    have y := congrArg Prod.snd e
    simp [u,ratPoint] at x y
    exact prim i ⟨by simp [x],by simp [y]⟩
  obtain ⟨J,pivot,lo,hi⟩ := two_classes pos u un q qn qd mk
  have counts : (Finset.univ.filter (fun i => prefersU (u i))).card = evenCount D Prod.snd := by
    simp [u,evenCount,prefersU_iff _ (prim _)]
  rw [counts] at lo hi
  rw [← beq] at pivot
  refine ⟨_,J,lower,upper,pivot.1,lo,hi,?_⟩
  exact (weighted_pivot (by omega) pivot hd (by omega) (by omega) (by omega) (by omega)).trans
    (rank_subst_le T adeg hd)

theorem rank_proved : RankTarget := by
  intro m hm k A hn factors d hd
  obtain ⟨a,J,lower,upper,jk,lo,hi,rank⟩ := rank_at_tilt (by decide : (1:ℤ) < 2) hm hn factors hd
  norm_num at lo hi
  omega

#print axioms rank_proved
end
end XrayMath.GhostGeneral
