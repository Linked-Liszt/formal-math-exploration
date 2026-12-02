import Mathlib

namespace FugledeF2

/-- Three leading coefficients, after multiplying by the collinearity weights.
The translated row identities give their moments of orders 0, 1 and 2. -/
theorem threeWeights {F : Type*} [Field F] {s t u A B C : F}
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (h₀ : A + B + C = 0)
    (h₁ : s*A + t*B + u*C = 0)
    (h₂ : s^2*A + t^2*B + u^2*C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have h : (s-t)*(s-u)*A = 0 := by
    linear_combination h₂ - (t+u)*h₁ + t*u*h₀
  have ha : A = 0 := (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hst) (sub_ne_zero.mpr hsu))
  have hb' : (t-u)*B = 0 := by
    linear_combination h₁ - u*h₀ - (s-u)*ha
  have hb := (mul_eq_zero.mp hb').resolve_left (sub_ne_zero.mpr htu)
  exact ⟨ha, hb, by simpa [ha,hb] using h₀⟩

/-- In each pair's plane the same functional separates the two site sets
if its kernel direction is forbidden for cross differences. -/
theorem separateParallelLines {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (L : V →ₗ[F] F) (A B : Set V) (v w : V) (hv : L v = 1) (hw : L w = 0)
    (plane : ∀ x ∈ A, ∀ y ∈ B, ∃ s t : F, x - y = s • v + t • w)
    (missing : ∀ x ∈ A, ∀ y ∈ B, ∀ t : F, x - y ≠ t • w) :
    Disjoint (L '' A) (L '' B) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  obtain ⟨s, t, h⟩ := plane x hx y hy
  have eq := congrArg L h
  have hs : s = 0 := by
    simpa [map_sub, map_add, map_smul, smul_eq_mul, hv, hw, hxy] using eq.symm
  exact missing x hx y hy t (by simpa [hs] using h)

/-- The common centroid functional embeds the disjoint line images in F_p. -/
theorem disjointLineImages {ι F : Type*} [DecidableEq F] [Fintype F]
    (I : Finset ι) (image : ι → Finset F) (m : ℕ)
    (hsize : ∀ i ∈ I, (image i).card = m)
    (hd : (I : Set ι).PairwiseDisjoint image) :
    I.card * m ≤ Fintype.card F := by
  classical
  have h := Finset.card_biUnion hd
  have eq : (I.biUnion image).card = I.card * m := by
    rw [h, Finset.sum_congr rfl hsize, Finset.sum_const, smul_eq_mul]
  rw [← eq]
  exact Finset.card_le_univ _

/-- One affine change of height anchors two distinct rows simultaneously.
The second identity records why every within-row height difference survives. -/
theorem anchorTwoRows {F : Type*} [Field F] (t u ht hu : F) (hne : t ≠ u) :
    ∃ A B : F, (ht + A + B*t = 0 ∧ hu + A + B*u = 0) ∧
      ∀ (v h k : F), (h + A + B*v) - (k + A + B*v) = h - k := by
  let B := (ht - hu) / (u - t)
  refine ⟨-ht - B*t, B, ⟨by ring, ?_⟩, ?_⟩
  · dsimp [B]
    field_simp [sub_ne_zero.mpr hne.symm]
    ring
  · intro v h k
    ring

#print axioms anchorTwoRows
#print axioms threeWeights
#print axioms separateParallelLines
#print axioms disjointLineImages
end FugledeF2
