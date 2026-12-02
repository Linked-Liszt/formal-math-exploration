import XrayMath.Ghost8.Evaluation
import XrayMath.Ghost8.Bezout
import XrayMath.Ghost8.Exceptions

namespace XrayMath.Ghost8
noncomputable section
open Ghost (PlanePoly Point MatchesThrough atSite)
open MvPolynomial

private theorem line_on_two (T : Finset Point) (ht : T.card ≤ 2) :
    ∃ l : PlanePoly, l ≠ 0 ∧ l.totalDegree ≤ 1 ∧ ∀ p ∈ T, atSite l p = 0 := by
  have hr := (evaluate 1 T).finrank_range_add_finrank_ker
  have hb := Submodule.finrank_le (LinearMap.range (evaluate 1 T))
  rw [Module.finrank_pi, Fintype.card_coe] at hb
  rw [show Module.finrank ℚ (V 1) = 3 from Ghost.bounded_dimension 1 (by decide)] at hr
  have : Nontrivial (LinearMap.ker (evaluate 1 T)) := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℚ (LinearMap.ker (evaluate 1 T)))
  obtain ⟨q,hq⟩ := exists_ne (0 : LinearMap.ker (evaluate 1 T))
  exact ⟨q.val.val,fun e => hq (Subtype.ext (Subtype.ext e)),
    (mem_restrictTotalDegree ..).mp q.val.prop,fun p hp => congrFun q.prop ⟨p,hp⟩⟩

private theorem conic_of_line {F G : Finset Point} (hd : Disjoint F G)
    (hm : MatchesThrough F G 8) {B : PlanePoly} (hn : B ≠ 0) (hb : B.totalDegree ≤ 1)
    (he : ((F ∪ G).filter (fun p => atSite B p ≠ 0)).card ≤ 9) :
    ∃ q : PlanePoly, q ≠ 0 ∧ q.totalDegree ≤ 2 ∧ ∀ p ∈ F ∪ G, atSite q p = 0 := by
  classical
  let E := (F ∪ G).filter (fun p => atSite B p ≠ 0)
  change E.card ≤ 9 at he
  obtain ⟨T,hT,ht⟩ := Finset.exists_subset_card_eq (min_le_right 2 E.card)
  obtain ⟨l,hl,deg,hz⟩ := line_on_two T (by omega)
  have hdeg : (B*l).totalDegree ≤ 2 := (totalDegree_mul ..).trans (by omega)
  refine ⟨_,mul_ne_zero hn hl,hdeg,remove_exceptions hd hm _ ?_⟩
  have sub : (F ∪ G).filter (fun p => atSite (B*l) p ≠ 0) ⊆ E \ T := by
    intro p hp
    obtain ⟨hp,hne⟩ := Finset.mem_filter.mp hp
    change (eval _ (B*l)) ≠ 0 at hne
    rw [map_mul] at hne
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hne
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hp,h₁⟩,fun h => h₂ (hz p h)⟩
  have hc := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset hT] at hc
  omega

/-- In degree four the multiples of any polynomial of degree at least three
form a space of dimension at most three. -/
private theorem escape_factor {F G : Finset Point} (dim : 4 ≤ Module.finrank ℚ (vanishing 4 F G))
    {f : PlanePoly} (hn : f ≠ 0) (hf : 3 ≤ f.totalDegree) :
    ∃ q ∈ vanishing 4 F G, ¬ f ∣ q.val := by
  classical
  by_contra! hall
  let M : V 1 →ₗ[ℚ] PlanePoly :=
    (LinearMap.mulLeft ℚ f).comp (restrictTotalDegree (Fin 2) ℚ 1).subtype
  let J := (restrictTotalDegree (Fin 2) ℚ 4).subtype.comp (vanishing 4 F G).subtype
  have hj : Function.Injective J := fun _ _ h => Subtype.ext (Subtype.ext h)
  have sub : LinearMap.range J ≤ LinearMap.range M := by
    rintro _ ⟨q,rfl⟩
    obtain ⟨r,hr⟩ := hall q.val q.prop
    refine ⟨⟨r,(mem_restrictTotalDegree ..).mpr ?_⟩,hr.symm⟩
    rcases eq_or_ne r 0 with rfl | h
    · simp
    · have := (mem_restrictTotalDegree ..).mp q.val.prop
      rw [hr,totalDegree_mul_of_isDomain hn h] at this
      omega
  have hdim := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj hj] at hdim
  have upper := LinearMap.finrank_range_le M
  rw [show Module.finrank ℚ (V 1) = 3 from Ghost.bounded_dimension 1 (by decide)] at upper
  exact (by decide : ¬4 ≤ 3) (dim.trans (hdim.trans upper))

theorem conic_of_four_quartics {F G : Finset Point} (hd : Disjoint F G)
    (hm : MatchesThrough F G 8) (size : 16 < (F ∪ G).card)
    (dim : 4 ≤ Module.finrank ℚ (vanishing 4 F G)) :
    ∃ q : PlanePoly, q ≠ 0 ∧ q.totalDegree ≤ 2 ∧ ∀ p ∈ F ∪ G, atSite q p = 0 := by
  classical
  let : NormalizedGCDMonoid PlanePoly := Classical.choice (inferInstance : Nonempty _)
  have descend (k : ℕ) (f : PlanePoly) (hf : f ≠ 0) (deg : f.totalDegree = k)
      (small : k ≤ 4) (hz : ∀ p ∈ F ∪ G, atSite f p = 0) :
      ∃ q : PlanePoly, q ≠ 0 ∧ q.totalDegree ≤ 2 ∧ ∀ p ∈ F ∪ G, atSite q p = 0 := by
    induction k using Nat.strong_induction_on generalizing f with
    | ind k ih =>
      by_cases low : k ≤ 2
      · exact ⟨f,hf,by omega,hz⟩
      obtain ⟨q,hq,nd⟩ := escape_factor dim hf (by omega)
      have qn : q.val ≠ 0 := fun e => nd (e ▸ dvd_zero f)
      have dq := (mem_restrictTotalDegree ..).mp q.prop
      let B := GCDMonoid.gcd f q.val
      obtain ⟨u,v,hu,hv,rel⟩ := extract_gcd f q.val
      change f = B*u at hu
      change q.val = B*v at hv
      have nz := mul_ne_zero_iff.mp (hu ▸ hf)
      have nv := (mul_ne_zero_iff.mp (hv ▸ qn)).2
      have du := totalDegree_mul_of_isDomain nz.1 nz.2
      have dv := totalDegree_mul_of_isDomain nz.1 nv
      have lt : B.totalDegree < k := by
        by_contra! ge
        have eu : u.totalDegree = 0 := by rw [hu,du] at deg; omega
        have ec := totalDegree_eq_zero_iff_eq_C.mp eu
        have cn : u.coeff 0 ≠ 0 := fun e => nz.2 (ec.trans (by simp [e]))
        apply nd
        refine ⟨C (u.coeff 0)⁻¹ * v,?_⟩
        rw [hv,hu,ec]
        rw [mul_assoc, ← mul_assoc (C _), ← map_mul]; simp [cn]
      let E := (F ∪ G).filter (fun p => atSite B p ≠ 0)
      have hbu : B.totalDegree + u.totalDegree ≤ 4 := by rw [← du,← hu,deg]; exact small
      have hbv : B.totalDegree + v.totalDegree ≤ 4 := by rwa [← dv,← hv]
      have hc := finite_bezout E nz.2 nv (by omega) (by omega) (gcd_isUnit_iff_isRelPrime.mp rel) (by
        intro p hp
        obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
        have h₀ := hz p hp
        have h₁ : atSite q.val p = 0 := congrFun hq ⟨p,hp⟩
        rw [hu] at h₀
        rw [hv] at h₁
        simp only [atSite,map_mul] at h₀ h₁
        exact ⟨(mul_eq_zero.mp h₀).resolve_left hn,(mul_eq_zero.mp h₁).resolve_left hn⟩)
      have bound := hc.trans (Nat.mul_le_mul (show u.totalDegree ≤ 4-B.totalDegree by omega)
        (show v.totalDegree ≤ 4-B.totalDegree by omega))
      rcases show B.totalDegree = 0 ∨ B.totalDegree = 1 ∨ B.totalDegree = 2 ∨ B.totalDegree = 3 by omega with b | b | b | b
      · have ec := totalDegree_eq_zero_iff_eq_C.mp b
        have hn : B.coeff 0 ≠ 0 := fun he => nz.1 (ec.trans (by simp [he]))
        have ne (p : Point) : atSite B p ≠ 0 := by rw [ec]; simpa [atSite] using hn
        have eqn : E = F ∪ G := Finset.filter_true_of_mem fun p _ => ne p
        rw [eqn,b] at bound
        omega
      · exact conic_of_line hd hm nz.1 b.le (by simpa [b] using bound)
      all_goals
        apply ih _ lt B nz.1 rfl (by omega)
        apply remove_exceptions hd hm
        change B.totalDegree + (E.card-1) ≤ 8
        rw [b] at bound ⊢
        omega
  have : Nontrivial (vanishing 4 F G) := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℚ (vanishing 4 F G))
  obtain ⟨q,hq⟩ := exists_ne (0 : vanishing 4 F G)
  exact descend _ q.val.val (fun e => hq (Subtype.ext (Subtype.ext e))) rfl
    ((mem_restrictTotalDegree ..).mp q.val.prop) (fun p hp => congrFun q.prop ⟨p,hp⟩)

#print axioms conic_of_four_quartics
end
end XrayMath.Ghost8
