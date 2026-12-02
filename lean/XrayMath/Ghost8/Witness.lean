import XrayMath.Ghost8.Statement

namespace XrayMath.Ghost8
open Ghost (Point Direction det xray)

private theorem xray_zero_outside {F : Finset Point} {v : Direction} {t : ℤ}
    (h : t ∉ F.image (det v)) : xray F v t = 0 := by
  simp only [xray, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun p hp he => h (he ▸ Finset.mem_image_of_mem _ hp)

theorem twelve_attained_proved :
    Disjoint exampleF exampleG ∧ exampleF.card = 12 ∧ exampleG.card = 12 ∧
    Nonparallel exampleD ∧ EqualXRays exampleD exampleF exampleG := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · unfold Nonparallel
    decide
  · have occupied : ∀ i : Fin 8, ∀ p ∈ exampleF ∪ exampleG,
          xray exampleF (exampleD i) (det (exampleD i) p) =
          xray exampleG (exampleD i) (det (exampleD i) p) := by decide
    intro i t
    by_cases ht : t ∈ (exampleF ∪ exampleG).image (det (exampleD i))
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
      exact occupied i p hp
    · rw [Finset.image_union, Finset.mem_union, not_or] at ht
      rw [xray_zero_outside ht.1, xray_zero_outside ht.2]

#print axioms twelve_attained_proved
end XrayMath.Ghost8
