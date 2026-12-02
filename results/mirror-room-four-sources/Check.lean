import Mathlib

/- The geometric hypotheses connecting a polygon to these finite data are
   proved in PROOF.md. This file checks the charge injection and arithmetic,
   including the local square obstruction, independently of the Python run. -/
namespace MirrorRoom
abbrev Site := ℤ × ℤ
abbrev Arrow := Site × Site

/-- A braced arrow has both transverse edges present at its tail.
    G denotes undirected adjacency in the contracted graph. -/
def Braced (G : Site → Site → Prop) (u v : Site) : Prop :=
  if u.1 = v.1 then G u (u.1 - 1, u.2) ∧ G u (u.1 + 1, u.2)
  else G u (u.1, u.2 - 1) ∧ G u (u.1, u.2 + 1)

/-- Given incoming edges from (x+a,y) and (x,y+b), the other two edges
    completing their square cannot both be present in a tree. -/
theorem elbow (G : Site → Site → Prop) (x y a b : ℤ)
    (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1)
    (noSquare : ¬ (G (x+a,y) (x+a,y+b) ∧ G (x,y+b) (x+a,y+b))) :
    ¬ Braced G (x+a,y) (x,y) ∨ ¬ Braced G (x,y+b) (x,y) := by
  classical
  by_contra! h
  apply noSquare
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [Braced, sub_eq_add_neg] at * <;> tauto

/-- Local alternatives: an opposite pair charges a braced outgoing arrow;
    a perpendicular pair charges an unbraced incoming arrow (elbow). In
    both cases PROOF.md shows that the charged tail is a non-source. -/
theorem charge_bound (G : Site → Site → Prop)
    (merges : Finset Site) (extra : Finset Arrow)
    (localCharge : ∀ p ∈ merges, ∃ e ∈ extra,
      (Braced G e.1 e.2 ∧ e.1 = p) ∨ (¬ Braced G e.1 e.2 ∧ e.2 = p)) :
    merges.card ≤ extra.card := by
  classical
  let owner (e : Arrow) := if Braced G e.1 e.2 then e.1 else e.2
  have hs : merges ⊆ extra.image owner := by
    intro p hp
    obtain ⟨e, he, h⟩ := localCharge p hp
    apply Finset.mem_image.mpr
    refine ⟨e, he, ?_⟩
    rcases h with ⟨hb, hp'⟩ | ⟨hb, hp'⟩ <;> simpa [owner, hb] using hp'
  exact (Finset.card_le_card hs).trans Finset.card_image_le

/-- The fan at an opposite merge fills a half-plane, hence sends a
    transversely supported arrow. At a right-angled merge the two
    directions can be written in this order, with independent signs. -/
def FanAtMerge (G : Site → Site → Prop) (arrows : Finset Arrow) (p : Site) : Prop :=
  (∃ v, (p, v) ∈ arrows ∧ Braced G p v) ∨
  (∃ a b : ℤ, (a = -1 ∨ a = 1) ∧ (b = -1 ∨ b = 1) ∧
    ((p.1+a,p.2), p) ∈ arrows ∧ ((p.1,p.2+b), p) ∈ arrows)

/-- A subgraph of a square-grid tree cannot contain the two remaining
    edges of a square when the first two edges enter the same vertex. -/
def SquareFree (G : Site → Site → Prop) (arrows : Finset Arrow) : Prop :=
  ∀ (x y a b : ℤ), (a = -1 ∨ a = 1) → (b = -1 ∨ b = 1) →
    ((x+a,y), (x,y)) ∈ arrows → ((x,y+b), (x,y)) ∈ arrows →
    ¬ (G (x+a,y) (x+a,y+b) ∧ G (x,y+b) (x+a,y+b))

theorem grid_charge_bound (G : Site → Site → Prop)
    (merges sources : Finset Site) (arrows extra : Finset Arrow)
    (extraSpec : ∀ e ∈ arrows, e.1 ∉ sources → e ∈ extra)
    (separate : ∀ p ∈ merges, p ∉ sources)
    (atSource : ∀ e ∈ arrows, e.1 ∈ sources → Braced G e.1 e.2)
    (noSquare : SquareFree G arrows)
    (fan : ∀ p ∈ merges, FanAtMerge G arrows p) :
    merges.card ≤ extra.card := by
  apply charge_bound G
  rintro ⟨x, y⟩ hp
  rcases fan _ hp with ⟨v, hv, hb⟩ | ⟨a, b, ha, hb, hA, hB⟩
  · exact ⟨((x,y),v), extraSpec _ hv (separate _ hp), Or.inl ⟨hb, rfl⟩⟩
  · rcases elbow G x y a b ha hb (noSquare _ _ _ _ ha hb hA hB) with hu | hu
    · exact ⟨(_, _), extraSpec _ hA (fun hs => hu (atSource _ hA hs)),
        Or.inr ⟨hu, rfl⟩⟩
    · exact ⟨(_, _), extraSpec _ hB (fun hs => hu (atSource _ hB hs)),
        Or.inr ⟨hu, rfl⟩⟩

/-- z and one count the vertices of indegree zero and one. The other
    vertices have indegree two. The sum of indegrees is V-1. -/
theorem sides_ge_twelve_sources (G : Site → Site → Prop)
    (merges sources : Finset Site) (arrows extra : Finset Arrow) (N T f Q z one : ℕ)
    (extraSpec : ∀ e ∈ arrows, e.1 ∉ sources → e ∈ extra)
    (separate : ∀ p ∈ merges, p ∉ sources)
    (atSource : ∀ e ∈ arrows, e.1 ∈ sources → Braced G e.1 e.2)
    (noSquare : SquareFree G arrows)
    (fan : ∀ p ∈ merges, FanAtMerge G arrows p)
    (tree : one + 2*merges.card + 1 = z + one + merges.card)
    (sourceCount : sources.card ≤ z) (flat : f ≤ extra.card)
    (tiles : T = 12*sources.card + 3*extra.card + Q)
    (euler : N+2*sources.card+f = T+2) :
    12*sources.card ≤ N := by
  have := grid_charge_bound G merges sources arrows extra extraSpec separate atSource noSquare fan
  omega

#print axioms elbow
#print axioms charge_bound
#print axioms grid_charge_bound
#print axioms sides_ge_twelve_sources
end MirrorRoom
