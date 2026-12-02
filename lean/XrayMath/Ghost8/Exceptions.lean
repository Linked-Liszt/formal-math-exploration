import XrayMath.Ghost.Bezout

namespace XrayMath.Ghost8
open Ghost (Point PlanePoly MatchesThrough atSite site_indicator)
noncomputable section
open MvPolynomial

theorem remove_exceptions {F G : Finset Point} (hfg : Disjoint F G)
    {s : ℕ} (hm : MatchesThrough F G s) (B : PlanePoly)
    (bound : B.totalDegree + (((F ∪ G).filter (fun p => atSite B p ≠ 0)).card - 1) ≤ s) :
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

#print axioms remove_exceptions
end
end XrayMath.Ghost8
