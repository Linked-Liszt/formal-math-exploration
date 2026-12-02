import XrayMath.Ghost.Statement

namespace XrayMath.Ghost

theorem sum_projection_eq {M : Type*} [AddCommMonoid M] {F G : Finset Point}
    {v : Direction} (h : ∀ t, xray F v t = xray G v t) (f : ℤ → M) :
    ∑ p ∈ F, f (det v p) = ∑ p ∈ G, f (det v p) := by
  let T := (F ∪ G).image (det v)
  have group (S : Finset Point) (hs : S ⊆ F ∪ G) :
      ∑ t ∈ T, xray S v t • f t = ∑ p ∈ S, f (det v p) := by
    simpa [xray] using Finset.sum_fiberwise_of_maps_to'
      (fun p hp => (Finset.mem_image_of_mem (det v) (hs hp) : det v p ∈ T)) f
  rw [← group F Finset.subset_union_left, ← group G Finset.subset_union_right]
  simp_rw [h]

theorem power_sum_eq {F G : Finset Point} {D : SevenDirections} (hx : EqualXRays D F G)
    (i : Fin 7) (k : ℕ) :
    ∑ p ∈ F, (det (D i) p) ^ k = ∑ p ∈ G, (det (D i) p) ^ k :=
  sum_projection_eq (hx i) (· ^ k)

theorem cards_eq {D : SevenDirections} {F G : Finset Point} (hx : EqualXRays D F G) :
    F.card = G.card := by
  simpa using sum_projection_eq (hx 0) (fun _ => (1 : ℕ))

theorem cancel_common {D : SevenDirections} {F G : Finset Point} (hx : EqualXRays D F G) :
    EqualXRays D (F \ G) (G \ F) := by
  intro i t
  let P := fun p : Point => det (D i) p = t
  have split (A B : Finset Point) :
      xray (A \ B) (D i) t + xray (A ∩ B) (D i) t = xray A (D i) t := by
    have diff : (A \ B).filter P = A.filter P \ B.filter P := by ext; simp; tauto
    have inter : (A ∩ B).filter P = A.filter P ∩ B.filter P := by ext; simp; tauto
    change ((A \ B).filter P).card + ((A ∩ B).filter P).card = (A.filter P).card
    rw [diff, inter, Finset.card_sdiff_add_card_inter]
  have h₁ := split F G
  have h₂ := split G F
  rw [Finset.inter_comm] at h₂
  rw [hx i t] at h₁
  omega

theorem difference_lower_bound_of_disjoint_bound
    (lower : ∀ (D : SevenDirections) (F G : Finset Point),
      Nonparallel D → Disjoint F G → F.Nonempty → EqualXRays D F G → 10 ≤ F.card)
    (D : SevenDirections) (F G : Finset Point) (hd : Nonparallel D)
    (hne : F ≠ G) (hx : EqualXRays D F G) : 10 ≤ (F \ G).card := by
  apply lower D _ (G \ F) hd
  · exact Finset.disjoint_left.mpr fun _ hp hq =>
      (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hq).1
  · exact Finset.sdiff_nonempty.mpr fun hs =>
      hne (Finset.eq_of_subset_of_card_le hs (cards_eq hx).ge)
  · exact cancel_common hx

#print axioms sum_projection_eq
#print axioms power_sum_eq
#print axioms difference_lower_bound_of_disjoint_bound
end XrayMath.Ghost
