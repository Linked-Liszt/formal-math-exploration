import XrayMath.Ghost.Cubics

namespace XrayMath.Ghost
noncomputable section
open MvPolynomial
private abbrev V (n : ℕ) := restrictTotalDegree (Fin 2) ℚ n

private def separator (p z : Point) : PlanePoly :=
  if p.1 = z.1 then C (((p.2 : ℚ) - z.2)⁻¹) * (X 1 - C (z.2 : ℚ))
  else C (((p.1 : ℚ) - z.1)⁻¹) * (X 0 - C (z.1 : ℚ))

private theorem separator_degree (p z : Point) : (separator p z).totalDegree ≤ 1 := by
  unfold separator
  split <;> apply (totalDegree_mul ..).trans <;>
    simpa only [totalDegree_C, zero_add] using (totalDegree_sub_C_le ..).trans (totalDegree_X ..).le

theorem site_indicator (S : Finset Point) (p : S) :
    ∃ q : restrictTotalDegree (Fin 2) ℚ (S.card-1), ∀ z : S, atSite q.val z = if p = z then 1 else 0 := by
  classical
  let q := ∏ z ∈ S.erase p.val, separator p z
  refine ⟨⟨q, (mem_restrictTotalDegree ..).mpr ?_⟩, fun z => ?_⟩
  · apply (totalDegree_finsetProd ..).trans
    have := Finset.sum_le_sum (s := S.erase p.val) (fun z _ => separator_degree p z)
    simpa [Finset.card_erase_of_mem p.prop] using this
  · simp only [q, atSite, map_prod]
    split
    · rename_i he
      subst z
      apply Finset.prod_eq_one
      intro y hy
      have hne := (Finset.mem_erase.mp hy).1
      by_cases h : p.val.1 = y.1
      · have h' : (p.val.2 : ℚ) ≠ y.2 := by exact_mod_cast (fun e => hne (Prod.ext h e).symm : p.val.2 ≠ y.2)
        simp [separator, h, sub_ne_zero.mpr h']
      · have h' : (p.val.1 : ℚ) ≠ y.1 := by exact_mod_cast h
        simp [separator, h, sub_ne_zero.mpr h']
    · rename_i he
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun e => he (Subtype.ext e.symm), z.prop⟩)
      simp [separator]; split <;> simp

private def ev9 (S : Finset Point) : V 9 →ₗ[ℚ] (S → ℚ) where
  toFun q p := atSite q.val p
  map_add' q r := by ext; simp [atSite]
  map_smul' c q := by ext; simp [atSite]

private theorem ev9_onto (S : Finset Point) (hs : S.card ≤ 10) :
    Function.Surjective (ev9 S) := by
  classical
  have interp (p : S) : ∃ q : V 9, ∀ z : S, atSite q.val z = if p = z then 1 else 0 := by
    obtain ⟨q,hq⟩ := site_indicator S p
    refine ⟨⟨q.val, (mem_restrictTotalDegree ..).mpr ?_⟩, hq⟩
    exact ((mem_restrictTotalDegree ..).mp q.prop).trans (by omega)
  choose q hq using interp
  intro f
  use ∑ p : S, f p • q p
  rw [map_sum]
  ext z
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  change ∑ p : S, f p * atSite (q p).val z = f z
  simp [hq]

private def multiples (f : PlanePoly) (hf : f.totalDegree ≤ 9) :
    V (9-f.totalDegree) →ₗ[ℚ] V 9 where
  toFun r := ⟨f * r.val, (mem_restrictTotalDegree ..).mpr ((totalDegree_mul ..).trans (by
    have := (mem_restrictTotalDegree ..).mp r.prop
    omega))⟩
  map_add' _ _ := Subtype.ext (mul_add ..)
  map_smul' _ _ := Subtype.ext (mul_smul_comm ..)

private theorem multiple_dim {f : PlanePoly} (hf : f ≠ 0) (hd : f.totalDegree ≤ 9) :
    Module.finrank ℚ (LinearMap.range (multiples f hd)) =
      Module.finrank ℚ (V (9 - f.totalDegree)) := by
  apply LinearMap.finrank_range_of_inj
  intro r t h
  exact Subtype.ext (mul_left_cancel₀ hf (congrArg Subtype.val h))

private theorem mem_multiples {f : PlanePoly} (hf : f ≠ 0) (hd : f.totalDegree ≤ 9) (q : V 9) :
    q ∈ LinearMap.range (multiples f hd) ↔ f ∣ q.val := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r.val, rfl⟩
  · rintro ⟨r, hr⟩
    refine ⟨⟨r, (mem_restrictTotalDegree ..).mpr ?_⟩, Subtype.ext hr.symm⟩
    obtain rfl | hne := eq_or_ne r 0
    · simp
    · have := (mem_restrictTotalDegree ..).mp q.prop
      rw [hr, totalDegree_mul_of_isDomain hf hne] at this
      omega

theorem finite_bezout (S : Finset Point) {f g : PlanePoly} (hf : f ≠ 0) (hg : g ≠ 0)
    (hm : f.totalDegree ≤ 3) (hn : g.totalDegree ≤ 3) (hrel : IsRelPrime f g)
    (hz : ∀ p ∈ S, atSite f p = 0 ∧ atSite g p = 0) :
    S.card ≤ f.totalDegree * g.totalDegree := by
  classical
  by_contra! hcard
  obtain ⟨T, hTS, hc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcard)
  have hten : T.card ≤ 10 := by rw [hc]; nlinarith [Nat.mul_le_mul hm hn]
  let A := LinearMap.range (multiples f (by omega))
  let B := LinearMap.range (multiples g (by omega))
  have hp := totalDegree_mul_of_isDomain hf hg
  have hd : (f*g).totalDegree ≤ 9 := by omega
  have hi : A ⊓ B = LinearMap.range (multiples (f*g) hd) := by
    ext q
    change (q ∈ LinearMap.range (multiples f _) ∧ q ∈ LinearMap.range (multiples g _)) ↔ _
    rw [mem_multiples hf, mem_multiples hg, mem_multiples (mul_ne_zero hf hg)]
    exact ⟨fun h => hrel.mul_dvd h.1 h.2, fun h => ⟨(dvd_mul_right ..).trans h, (dvd_mul_left ..).trans h⟩⟩
  have hk : A ⊔ B ≤ LinearMap.ker (ev9 T) := by
    apply sup_le
    all_goals
      rintro q ⟨r, rfl⟩
      apply _root_.funext
      intro z
      change atSite (_ * r.val) z = 0
      simp only [atSite, map_mul]
      first
      | exact mul_eq_zero_of_left (hz _ (hTS z.prop)).1 _
      | exact mul_eq_zero_of_left (hz _ (hTS z.prop)).2 _
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hi, multiple_dim (mul_ne_zero hf hg), multiple_dim hf, multiple_dim hg, hp] at hdim
  have hbound := Submodule.finrank_mono hk
  have hr := (ev9 T).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (ev9_onto T hten), finrank_top, Module.finrank_pi, Fintype.card_coe, hc] at hr
  simp only [V, bounded_dimension _ (show 9 ≤ 9 by decide)] at hr
  simp only [V, bounded_dimension _ (Nat.sub_le 9 _)] at hdim
  have arithmetic (m n a b : ℕ) (hm : m ≤ 3) (hn : n ≤ 3) (hab : a ≤ b)
      (h₁ : a + ((9-(m+n)+1)*(9-(m+n)+2)/2) =
        (9-m+1)*(9-m+2)/2 + (9-n+1)*(9-n+2)/2)
      (h₂ : (m*n).succ + b = 55) : False := by
    interval_cases m <;> interval_cases n <;> omega
  exact arithmetic _ _ _ _ hm hn hbound hdim hr

#print axioms finite_bezout
end
end XrayMath.Ghost
