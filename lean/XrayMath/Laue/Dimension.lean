import XrayMath.Laue.Frame

namespace XrayMath.Laue
noncomputable section
open Module
variable {H : Set Vec} {b : Basis I ℝ Vec} {U : Finset I}

private abbrev Params (H : Set Vec) (b : Basis I ℝ Vec) (U : Finset I) :=
  (components H b U → ℝ) × (↥Uᶜ → Vec)

private def cols (A : Vec ≃ₗ[ℝ] Vec) (p : Params H b U) (i : I) : Vec :=
  if h : i ∈ U then p.1 (Quot.mk _ ⟨i,h⟩) • A (b i)
  else p.2 ⟨i,Finset.mem_compl.mpr h⟩

private theorem allowed (A : Vec ≃ₗ[ℝ] Vec) (ad : Adapted H b U) (p : Params H b U) :
    b.constr ℝ (cols A p) ∈ solutions H A := by
  intro v hv
  by_cases hz : v = 0
  · exact ⟨0,by simp [hz]⟩
  obtain ⟨k,hk⟩ : ∃ k, b.repr v k ≠ 0 := by
    by_contra! zero
    exact hz (b.repr.injective (by ext i; simp [zero]))
  have hku : k ∈ U := by by_contra h; exact hk (ad.2 v hv k h)
  let t := p.1 (Quot.mk _ ⟨k,hku⟩)
  refine ⟨t,?_⟩
  rw [b.constr_apply_fintype ℝ]
  conv_rhs => rw [← b.sum_repr v, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases z : b.repr v i = 0
  · simp [b.equivFun_apply,z]
  have hi : i ∈ U := by by_contra h; exact z (ad.2 v hv i h)
  have eq : (Quot.mk _ ⟨i,hi⟩ : components H b U) = Quot.mk _ ⟨k,hku⟩ :=
    Quot.sound ⟨v,hv,z,hk⟩
  change b.equivFun v i • cols A p i = t • A (b.repr v i • b i)
  rw [cols,dif_pos hi,eq,map_smul,b.equivFun_apply]
  exact smul_comm _ _ _

private def synth (A : Vec ≃ₗ[ℝ] Vec) (ad : Adapted H b U) :
    Params H b U →ₗ[ℝ] solutions H A where
  toFun p := ⟨b.constr ℝ (cols A p),allowed A ad p⟩
  map_add' p q := by
    apply Subtype.ext
    change b.constr ℝ _ = b.constr ℝ _ + b.constr ℝ _
    rw [← map_add]
    congr 1
    funext i
    by_cases hi : i ∈ U <;> simp [cols,hi]
    exact add_smul _ _ _
  map_smul' r p := by
    apply Subtype.ext
    change b.constr ℝ _ = r • b.constr ℝ _
    rw [← map_smul]
    congr 1
    funext i
    by_cases hi : i ∈ U <;> simp [cols,hi]
    exact mul_smul _ _ _

private theorem synth_bijective (A : Vec ≃ₗ[ℝ] Vec) (ad : Adapted H b U) :
    Function.Bijective (synth A ad) := by
  constructor
  · intro p q eq
    have he := b.constr ℝ |>.injective (congrArg Subtype.val eq)
    change cols A p = cols A q at he
    apply Prod.ext
    · funext k
      induction k using Quot.ind with
      | _ i =>
        have hh := congrFun he i.val
        simp only [cols,dite_eq_left i.prop] at hh
        exact smul_left_injective ℝ (by simpa using b.ne_zero i.val : A (b i.val) ≠ 0) hh
    · funext i
      have hh := congrFun he i.val
      simpa [cols,Finset.mem_compl.mp i.prop] using hh
  · intro X
    choose s hs using fun i : ↥U => X.prop _ (ad.1 i i.prop)
    let d (i : I) : ℝ := if hi : i ∈ U then s ⟨i,hi⟩ else 0
    have agree (i j : ↥U) (edge : ∃ v ∈ H, b.repr v i ≠ 0 ∧ b.repr v j ≠ 0) : s i = s j := by
      obtain ⟨v,hv,hi,hj⟩ := edge
      obtain ⟨t,ht⟩ := X.prop v hv
      have hc (l : I) : b.repr v l • X.val (b l) = b.repr v l • (d l • A (b l)) := by
        by_cases hl : l ∈ U
        · simp [d,hl,hs ⟨l,hl⟩]
        · simp [ad.2 v hv l hl]
      have e := (coordinate_scale b A X.val d v t hc ht i hi).trans
        (coordinate_scale b A X.val d v t hc ht j hj).symm
      simpa [d,i.prop,j.prop] using e
    refine ⟨(Quot.lift s agree,fun i => X.val (b i.val)),Subtype.ext ?_⟩
    apply b.ext
    intro i
    change b.constr ℝ _ (b i) = _
    rw [b.constr_basis]
    by_cases hi : i ∈ U
    · simpa [cols,hi] using (hs ⟨i,hi⟩).symm
    · simp [cols,hi]

theorem dimension_result : DimensionTarget := by
  classical
  intro H A b U ad
  letI : Finite (components H b U) := Quot.finite _
  letI := Fintype.ofFinite (components H b U)
  rw [← (LinearEquiv.ofBijective _ (synth_bijective A ad)).finrank_eq]
  simp [Params,finrank_prod,finrank_pi,finrank_pi_fintype,Nat.card_eq_fintype_card,
    Vec,Finset.card_compl,Nat.mul_comm]

end
end XrayMath.Laue
