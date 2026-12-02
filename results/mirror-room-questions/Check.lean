import Mathlib

namespace MirrorQuestions

/-- Consecutive sectors of a grid fan, numbered counterclockwise from east. -/
def occupied (start length s : Fin 8) : Prop :=
  (s.val + 8 - start.val) % 8 ≤ length.val

/-- At a corner of a complete square the east and north spokes are present.
If the quadrant between them has a missing sector, both exterior spokes
are full. The proof checks all eight starts and all eight nonzero lengths. -/
theorem square_gap :
    ∀ (start length : Fin 8),
      let S := occupied start length
      (S 7 ∨ S 0) → (S 1 ∨ S 2) → ¬ (S 0 ∧ S 1) →
        S 3 ∧ S 4 ∧ S 5 ∧ S 6 := by
  unfold occupied
  decide +kernel

/-- Count a first assignment and a disjoint second assignment of spare arrows. -/
theorem two_charges {α β : Type*} [DecidableEq β] (merges : Finset α)
    (extra : Finset β) (charge : α → β) (served : α → Prop)
    (valid : ∀ p ∈ merges, charge p ∈ extra)
    (first : ∀ p ∈ merges, ∀ q ∈ merges, served p → served q → charge p = charge q → p = q)
    (second : ∀ p ∈ merges, ∀ q ∈ merges, ¬served p → ¬served q → charge p = charge q → p = q)
    (spare : ∀ p ∈ merges, ∀ q ∈ merges, served p → ¬served q → charge p ≠ charge q) :
    merges.card ≤ extra.card := by
  classical
  have inj : Set.InjOn charge (merges : Set α) := by
    intro p hp q hq he
    by_cases a : served p <;> by_cases b : served q
    · exact first p hp q hq a b he
    · exact (spare p hp q hq a b he).elim
    · exact (spare q hq p hp b a he.symm).elim
    · exact second p hp q hq a b he
  rw [← Finset.card_image_of_injOn inj]
  exact Finset.card_le_card (Finset.image_subset_iff.mpr valid)

/-- Geometric counts are supplied by fan contraction and the square-gap proof. -/
theorem disjoint_holes (N M K f Q h : ℕ)
    (charge : M+h ≤ K+1) (flat : f ≤ K)
    (count : N+2*h+f = 10*M+2+3*K+Q) :
    12*M ≤ N ∧ (N = 12*M ↔ K+1=M+h ∧ f=K ∧ Q=0) := by omega

theorem pinch_bound (N M K f Q : ℕ)
    (charge : M ≤ K+2) (flat : f ≤ K)
    (count : N+f = 10*M+2+3*K+Q) : 12*M ≤ N+2 := by omega

theorem collar_parity (crossings angles edges : ℕ)
    (sectors : (crossings+edges)%2 = angles%2)
    (turning : angles = 6*(edges+2)) : crossings%2=edges%2 := by omega

#print axioms square_gap
#print axioms two_charges
#print axioms disjoint_holes
#print axioms pinch_bound
#print axioms collar_parity

end MirrorQuestions
