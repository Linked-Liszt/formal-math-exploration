import XrayMath.Ghost.Bezout

namespace XrayMath.Ghost
noncomputable section
open MvPolynomial

private theorem remove_exceptions {F G : Finset Point} (hfg : Disjoint F G)
    (hm : MatchesThrough F G 7) (B : PlanePoly)
    (bound : B.totalDegree + (((F ∪ G).filter (fun p => atSite B p ≠ 0)).card - 1) ≤ 7) :
    ∀ p ∈ F ∪ G, atSite B p = 0 := by
  classical
  intro p hp
  by_contra hn
  let E := (F ∪ G).filter (fun z => atSite B z ≠ 0)
  have hpE : p ∈ E := Finset.mem_filter.mpr ⟨hp,hn⟩
  obtain ⟨r, hr⟩ := site_indicator E ⟨p,hpE⟩
  have deg := (mem_restrictTotalDegree ..).mp r.prop
  have e := hm (B*r.val) ((totalDegree_mul ..).trans
    ((Nat.add_le_add_left deg _).trans bound))
  have point (z : Point) (hz : z ∈ F ∪ G) :
      atSite (B*r.val) z = if p = z then atSite B p else 0 := by
    simp only [atSite, map_mul]
    change atSite B z * atSite r.val z = _
    by_cases h : z ∈ E
    · have ht := hr ⟨z,h⟩
      simp only [Subtype.mk.injEq] at ht
      rw [ht]
      by_cases e : p = z <;> simp [e] <;> subst z <;> rfl
    · have zero : atSite B z = 0 := by
        by_contra he
        exact h (Finset.mem_filter.mpr ⟨hz, he⟩)
      simp [zero, show p ≠ z by rintro rfl; exact hn zero]
  have group (S : Finset Point) (hs : S ⊆ F ∪ G) :
      ∑ z ∈ S, atSite (B*r.val) z = if p ∈ S then atSite B p else 0 := by
    rw [Finset.sum_congr rfl (fun z hz => point z (hs hz))]
    simp
  rw [group F Finset.subset_union_left, group G Finset.subset_union_right] at e
  rcases Finset.mem_union.mp hp with hf | hg
  · simp [hf, Finset.disjoint_left.mp hfg hf, hn] at e
  · simp [hg, Finset.disjoint_left.mp hfg.symm hg] at e
    exact hn e.symm

set_option maxHeartbeats 1200000 in
theorem common_conic {F G : Finset Point} (hfg : Disjoint F G) (hcard : F.card = G.card)
    (hm : MatchesThrough F G 7) (hdim : 2 ≤ Module.finrank ℚ (commonCubics F G)) :
    ∃ B : PlanePoly, B ≠ 0 ∧ B.totalDegree ≤ 2 ∧ ∀ p ∈ F ∪ G, atSite B p = 0 := by
  classical
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank hdim
  let q (i : Fin 2) : PlanePoly := (v i).val.val
  have not_prop (c : ℚ) : c • q 1 ≠ q 0 := by
    intro he
    have hi := (linearIndependent_fin2 (K := ℚ) (f := v)).mp hv
    exact hi.2 c (Subtype.ext (Subtype.ext he))
  have qnz (i : Fin 2) : q i ≠ 0 := fun h => hv.ne_zero i (Subtype.ext (Subtype.ext h))
  have qdeg (i : Fin 2) : (q i).totalDegree ≤ 3 := (mem_restrictTotalDegree ..).mp (v i).val.prop
  have qzero (i : Fin 2) (p : Point) (hp : p ∈ F ∪ G) : atSite (q i) p = 0 :=
    congrFun (show evaluate (F ∪ G) (v i).val = 0 from (v i).prop) ⟨p,hp⟩
  let : NormalizedGCDMonoid PlanePoly := Classical.choice (inferInstance : Nonempty _)
  let B := GCDMonoid.gcd (q 0) (q 1)
  obtain ⟨f,g,hf,hg,hrel⟩ := extract_gcd (q 0) (q 1)
  change q 0 = B*f at hf
  change q 1 = B*g at hg
  have nz := (mul_ne_zero_iff.mp (hf ▸ qnz 0))
  have nz' := (mul_ne_zero_iff.mp (hg ▸ qnz 1))
  have dm := qdeg 0
  have dn := qdeg 1
  rw [hf, totalDegree_mul_of_isDomain nz.1 nz.2] at dm
  rw [hg, totalDegree_mul_of_isDomain nz'.1 nz'.2] at dn
  have hB : B.totalDegree ≤ 2 := by
    by_contra! h
    have ef := totalDegree_eq_zero_iff_eq_C.mp (show f.totalDegree = 0 by omega)
    have eg := totalDegree_eq_zero_iff_eq_C.mp (show g.totalDegree = 0 by omega)
    let a := f.coeff 0
    let b := g.coeff 0
    have hb : b ≠ 0 := fun h => nz'.2 ((show g = C b from eg).trans (by rw [h, map_zero]))
    apply not_prop (a/b)
    rw [hf,hg, show f = C a from ef, show g = C b from eg, ← C_mul']
    rw [mul_left_comm, ← map_mul, div_mul_cancel₀ a hb]
  refine ⟨B,nz.1,hB,remove_exceptions hfg hm B ?_⟩
  let E := (F ∪ G).filter (fun p => atSite B p ≠ 0)
  have hc := finite_bezout E nz.2 nz'.2 (by omega) (by omega) (gcd_isUnit_iff_isRelPrime.mp hrel) (by
    intro p hp
    obtain ⟨hp,hpB⟩ := Finset.mem_filter.mp hp
    have h₀ := qzero 0 p hp
    have h₁ := qzero 1 p hp
    rw [hf] at h₀
    rw [hg] at h₁
    simp only [atSite,map_mul] at h₀ h₁
    exact ⟨(mul_eq_zero.mp h₀).resolve_left hpB,(mul_eq_zero.mp h₁).resolve_left hpB⟩)
  change B.totalDegree + (E.card - 1) ≤ 7
  have bound := hc.trans (Nat.mul_le_mul (show f.totalDegree ≤ 3-B.totalDegree by omega)
    (show g.totalDegree ≤ 3-B.totalDegree by omega))
  rcases show B.totalDegree = 0 ∨ B.totalDegree = 1 ∨ B.totalDegree = 2 by omega with h | h | h
  · have e := totalDegree_eq_zero_iff_eq_C.mp h
    have hn : B.coeff 0 ≠ 0 := fun he => nz.1 (e.trans (by simp [he]))
    have ne (p : Point) : atSite B p ≠ 0 := by rw [e]; simpa [atSite] using hn
    have he : E = F ∪ G := Finset.filter_true_of_mem fun p _ => ne p
    rw [he, Finset.card_union_of_disjoint hfg, hcard] at bound ⊢
    simp [h] at bound ⊢
    omega
  all_goals rw [h] at bound ⊢; omega

#print axioms common_conic
end
end XrayMath.Ghost
