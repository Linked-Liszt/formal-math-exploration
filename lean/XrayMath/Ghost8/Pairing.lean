import XrayMath.Ghost8.Evaluation

namespace XrayMath.Ghost8
open Ghost (Point PlanePoly atSite MatchesThrough mixed)
open MvPolynomial
noncomputable section

private def weighted {I : Type*} [Fintype I] (w : I → ℚ) :
    LinearMap.BilinForm ℚ (I → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => ∑ i, w i * x i * y i)
    (by intros; simp [mul_add,add_mul,Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum,mul_left_comm,mul_comm,mul_assoc])
    (by intros; simp [mul_add,Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum,mul_left_comm,mul_comm,mul_assoc])

private theorem weighted_nondegenerate {I : Type*} [Fintype I] (w : I → ℚ) (nz : ∀ i, w i ≠ 0) :
    (weighted w).Nondegenerate := by
  classical
  constructor <;> intro x hx <;> ext i
  all_goals
    have h := hx (fun j => if i = j then 1 else 0)
    simp [weighted, mul_ite,ite_mul] at h
    exact h.resolve_left (nz i)

/-- A Gram matrix on vectors orthogonal to a totally isotropic space E. -/
theorem gram_rank_bound {M : Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    {k : ℕ} (B : LinearMap.BilinForm ℚ M) (hn : B.Nondegenerate)
    (E : Submodule ℚ M) (iso : E ≤ B.orthogonal E) (v : Fin k → M)
    (hv : ∀ i, v i ∈ B.orthogonal E) (hv' : ∀ i, ∀ x ∈ E, B (v i) x = 0) :
    (Matrix.of (fun i j => B (v i) (v j))).rank + 2*Module.finrank ℚ E ≤ Module.finrank ℚ M := by
  let K := B.orthogonal E
  let T : K →ₗ[ℚ] (Fin k → ℚ) := LinearMap.pi (fun i => (B (v i)).domRestrict K)
  have sub : E.comap K.subtype ≤ T.ker := by
    intro x hx
    exact funext fun i => hv' i x.val hx
  have lower := Submodule.finrank_mono sub
  rw [(Submodule.comapSubtypeEquivOfLe iso).finrank_eq] at lower
  let H := Matrix.of (fun i j => B (v i) (v j))
  have image : Submodule.span ℚ (Set.range H.col) ≤ T.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨v j,hv j⟩,rfl⟩
  have upper := Submodule.finrank_mono image
  rw [Matrix.finrank_span_range_col] at upper
  have dims := T.finrank_range_add_finrank_ker
  have dk : Module.finrank ℚ K = Module.finrank ℚ M - Module.finrank ℚ E :=
    LinearMap.BilinForm.finrank_orthogonal hn E
  have le := Submodule.finrank_le E
  change H.rank + _ ≤ _
  omega

private def mono4 (i : Fin 5) : PlanePoly := X 0 ^ i.val * X 1 ^ (4-i.val)

private theorem mono4_deg (i : Fin 5) : (mono4 i).totalDegree ≤ 4 := by
  apply (totalDegree_mul ..).trans
  simp [totalDegree_X_pow]
  omega

def middleMoment (F G : Finset Point) : Matrix (Fin 5) (Fin 5) ℚ :=
  fun i j => mixed F G (i.val+j.val) (8-(i.val+j.val))

theorem middle_rank_bound {F G : Finset Point} (hd : Disjoint F G)
    (hc : F.card = G.card) (hm : MatchesThrough F G 7) :
    (middleMoment F G).rank ≤ 2*(F.card - Module.finrank ℚ (evaluate 3 (F ∪ G)).range) := by
  classical
  let S := F ∪ G
  let w (p : S) : ℚ := if p.val ∈ F then 1 else -1
  let B := weighted w
  let val (q : PlanePoly) (p : S) := atSite q p.val
  have calcB (q r : PlanePoly) : B (val q) (val r) =
      ∑ p ∈ F, atSite (q*r) p - ∑ p ∈ G, atSite (q*r) p := by
    change ∑ p : S, (if p.val ∈ F then (1:ℚ) else -1)*atSite q p.val*atSite r p.val = _
    let f (p : Point) := (if p ∈ F then (1:ℚ) else -1)*atSite q p*atSite r p
    change ∑ p : S, f p.val = _
    change ∑ p ∈ S.attach, f p.val = _
    rw [Finset.sum_attach S f]
    change ∑ p ∈ F ∪ G, f p = _
    rw [Finset.sum_union hd, sub_eq_add_neg,← Finset.sum_neg_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro p hp
      simp [f,hp,atSite]
    · apply Finset.sum_congr rfl
      intro p hp
      simp [f,Finset.disjoint_right.mp hd hp,atSite]
  have orth (q r : PlanePoly) (deg : q.totalDegree + r.totalDegree ≤ 7) :
      B (val q) (val r) = 0 := by
    rw [calcB, sub_eq_zero]
    exact hm _ ((totalDegree_mul ..).trans deg)
  let E := (evaluate 3 S).range
  have bound := gram_rank_bound B (weighted_nondegenerate w (by intro p; dsimp [w]; split <;> norm_num))
    E (by
      rintro _ ⟨q,rfl⟩ _ ⟨r,rfl⟩
      exact orth r.val q.val (by have := (mem_restrictTotalDegree ..).mp q.prop
                                 have := (mem_restrictTotalDegree ..).mp r.prop
                                 omega))
    (fun i => val (mono4 i))
    (by
      rintro i _ ⟨r,rfl⟩
      apply orth r.val (mono4 i)
      have := (mem_restrictTotalDegree ..).mp r.prop
      have := mono4_deg i
      omega)
    (by
      rintro i _ ⟨r,rfl⟩
      apply orth (mono4 i) r.val
      have := (mem_restrictTotalDegree ..).mp r.prop
      have := mono4_deg i
      omega)
  have he : Matrix.of (fun i j => B (val (mono4 i)) (val (mono4 j))) = middleMoment F G := by
    ext i j
    change B _ _ = mixed F G _ _
    rw [calcB]
    have ar : 8-(i.val+j.val) = (4-i.val)+(4-j.val) := by omega
    simp [mixed,mono4,atSite,ar,pow_add,mul_assoc,mul_left_comm,mul_comm]
  rw [he, Module.finrank_pi, Fintype.card_coe, show S.card = F.card+F.card by
    simp [S, Finset.card_union_of_disjoint hd,hc]] at bound
  change (middleMoment F G).rank ≤ 2*(F.card - Module.finrank ℚ E)
  omega

#print axioms gram_rank_bound
#print axioms middle_rank_bound
end
end XrayMath.Ghost8
