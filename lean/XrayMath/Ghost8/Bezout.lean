import XrayMath.Ghost.Bezout

namespace XrayMath.Ghost8
open Ghost (Point PlanePoly atSite site_indicator)
noncomputable section
open MvPolynomial
private abbrev V (n : ℕ) := restrictTotalDegree (Fin 2) ℚ n

private abbrev Triangle (n : ℕ) :=
  {p : Fin (n+1) × Fin (n+1) // p.1.val + p.2.val ≤ n}

private def exponents (n : ℕ) :
    {d : Fin 2 →₀ ℕ // d.sum (fun _ e => e) ≤ n} ≃ Triangle n where
  toFun d := by
    have h : d.val 0 + d.val 1 ≤ n := by simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using d.prop
    exact ⟨(⟨d.val 0, by omega⟩, ⟨d.val 1, by omega⟩), h⟩
  invFun p := ⟨Finsupp.equivFunOnFinite.symm ![p.val.1.val, p.val.2.val], by
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using p.prop⟩
  left_inv d := by ext i; fin_cases i <;> simp
  right_inv p := by ext <;> simp

set_option maxRecDepth 16000 in
theorem bounded_dimension (n : ℕ) (hn : n ≤ 16) :
    Module.finrank ℚ (restrictTotalDegree (Fin 2) ℚ n) = (n+1)*(n+2)/2 := by
  unfold restrictTotalDegree
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℚ _)]
  apply (Nat.card_congr (exponents n)).trans
  rw [Nat.card_eq_fintype_card]
  interval_cases n <;> decide

private def ev16 (S : Finset Point) : V 16 →ₗ[ℚ] (S → ℚ) where
  toFun q p := atSite q.val p
  map_add' q r := by ext; simp [atSite]
  map_smul' c q := by ext; simp [atSite]

private theorem ev16_onto (S : Finset Point) (hs : S.card ≤ 17) :
    Function.Surjective (ev16 S) := by
  classical
  have interp (p : S) : ∃ q : V 16, ∀ z : S, atSite q.val z = if p = z then 1 else 0 := by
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

private def multiples (f : PlanePoly) (hf : f.totalDegree ≤ 16) :
    V (16-f.totalDegree) →ₗ[ℚ] V 16 where
  toFun r := ⟨f * r.val, (mem_restrictTotalDegree ..).mpr ((totalDegree_mul ..).trans (by
    have := (mem_restrictTotalDegree ..).mp r.prop
    omega))⟩
  map_add' _ _ := Subtype.ext (mul_add ..)
  map_smul' _ _ := Subtype.ext (mul_smul_comm ..)

private theorem multiple_dim {f : PlanePoly} (hf : f ≠ 0) (hd : f.totalDegree ≤ 16) :
    Module.finrank ℚ (LinearMap.range (multiples f hd)) =
      Module.finrank ℚ (V (16 - f.totalDegree)) := by
  apply LinearMap.finrank_range_of_inj
  intro r t h
  exact Subtype.ext (mul_left_cancel₀ hf (congrArg Subtype.val h))

private theorem mem_multiples {f : PlanePoly} (hf : f ≠ 0) (hd : f.totalDegree ≤ 16) (q : V 16) :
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
    (hm : f.totalDegree ≤ 4) (hn : g.totalDegree ≤ 4) (hrel : IsRelPrime f g)
    (hz : ∀ p ∈ S, atSite f p = 0 ∧ atSite g p = 0) :
    S.card ≤ f.totalDegree * g.totalDegree := by
  classical
  by_contra! hcard
  obtain ⟨T, hTS, hc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcard)
  have hseventeen : T.card ≤ 17 := by rw [hc]; nlinarith [Nat.mul_le_mul hm hn]
  let A := LinearMap.range (multiples f (by omega))
  let B := LinearMap.range (multiples g (by omega))
  have hp := totalDegree_mul_of_isDomain hf hg
  have hd : (f*g).totalDegree ≤ 16 := by omega
  have hi : A ⊓ B = LinearMap.range (multiples (f*g) hd) := by
    ext q
    change (q ∈ LinearMap.range (multiples f _) ∧ q ∈ LinearMap.range (multiples g _)) ↔ _
    rw [mem_multiples hf, mem_multiples hg, mem_multiples (mul_ne_zero hf hg)]
    exact ⟨fun h => hrel.mul_dvd h.1 h.2, fun h => ⟨(dvd_mul_right ..).trans h, (dvd_mul_left ..).trans h⟩⟩
  have hk : A ⊔ B ≤ LinearMap.ker (ev16 T) := by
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
  have hr := (ev16 T).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (ev16_onto T hseventeen), finrank_top, Module.finrank_pi, Fintype.card_coe, hc] at hr
  simp only [V, bounded_dimension _ (show 16 ≤ 16 by decide)] at hr
  simp only [V, bounded_dimension _ (Nat.sub_le 16 _)] at hdim
  have arithmetic (m n a b : ℕ) (hm : m ≤ 4) (hn : n ≤ 4) (hab : a ≤ b)
      (h₁ : a + ((16-(m+n)+1)*(16-(m+n)+2)/2) =
        (16-m+1)*(16-m+2)/2 + (16-n+1)*(16-n+2)/2)
      (h₂ : (m*n).succ + b = 153) : False := by
    interval_cases m <;> interval_cases n <;> omega
  exact arithmetic _ _ _ _ hm hn hbound hdim hr

#print axioms finite_bezout
end
end XrayMath.Ghost8
