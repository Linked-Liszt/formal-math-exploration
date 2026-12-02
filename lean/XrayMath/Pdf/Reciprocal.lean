import XrayMath.Pdf.BasisTheta

namespace XrayMath.Pdf
open scoped RealInnerProductSpace

/-- An orthogonal equivalence of reciprocal lattices preserves the two characters
when their arguments in cycles differ by an integer at every reciprocal vector. -/
def MatchingCharacters (b c : Cell) (v w : Plane) : Prop :=
  ∃ F : Plane ≃ₗᵢ[ℝ] Plane,
    (∀ q, q ∈ lattice (reciprocal b) ↔ F q ∈ lattice (reciprocal c)) ∧
    ∀ q ∈ lattice (reciprocal b), ∃ n : ℤ, (n : ℝ) = ⟪q,v⟫ - ⟪F q,w⟫

/-- The shape and character reconstruction assertion of paper Lemmas 3–8. -/
def ReciprocalRigidity : Prop :=
  ∀ (b c : Cell) (v w : Plane), (2 : ℤ) • v ∉ lattice b → (2 : ℤ) • w ∉ lattice c →
    cellArea b = cellArea c → (∀ t, weight b v t = weight c w t) → MatchingCharacters b c v w

private lemma pattern_iff (b : Cell) (v x : Plane) :
    x ∈ pattern b v ↔ x ∈ lattice b ∨ x-v ∈ lattice b := by
  constructor
  · rintro (hx | ⟨y,hy,rfl⟩)
    · exact Or.inl hx
    · exact Or.inr (by simpa using hy)
  · rintro (hx | hx)
    · exact Or.inl hx
    · exact Or.inr ⟨x-v,hx,sub_add_cancel ..⟩

theorem pattern_isometry_of_match {b c : Cell} {v w : Plane} (h : MatchingCharacters b c v w) :
    ∃ f : Plane ≃ᵢ Plane, f '' pattern b v = pattern c w := by
  obtain ⟨F,hF,hphase⟩ := h
  have hl (x : Plane) : x ∈ lattice b ↔ F x ∈ lattice c := by
    rw [mem_lattice_iff_pairings, mem_lattice_iff_pairings]
    constructor
    · intro hx k hk
      obtain ⟨q,rfl⟩ := F.surjective k
      simpa only [F.inner_map_map] using hx q ((hF q).mpr hk)
    · intro hx q hq
      simpa only [F.inner_map_map] using hx (F q) ((hF q).mp hq)
  have hd : F v - w ∈ lattice c := by
    rw [mem_lattice_iff_pairings]
    intro k hk
    obtain ⟨q,rfl⟩ := F.surjective k
    rw [inner_sub_right, F.inner_map_map]
    exact hphase q ((hF q).mpr hk)
  refine ⟨F.toIsometryEquiv, ?_⟩
  ext y
  obtain ⟨x,rfl⟩ := F.surjective y
  change F x ∈ F '' pattern b v ↔ _
  rw [F.injective.mem_set_image, pattern_iff, pattern_iff, hl, hl, map_sub]
  apply or_congr_right
  constructor
  · intro hx
    convert (lattice c).add_mem hx hd using 1; abel
  · intro hx
    convert (lattice c).sub_mem hx hd using 1; abel

/-- Extinction of a primitive direction forces its double to contribute the full weight. -/
theorem double_visibility {x : ℝ} (h : 1 + Real.cos x = 0) :
    1 + Real.cos (2*x) = 2 := by rw [Real.cos_two_mul]; nlinarith

/-- The primitive multiplicity at a first visible shell is at most two. -/
theorem first_visible_multiple_le_two (v : Plane) (x : ℝ) (m : ℕ)
    (hm : 2 ≤ m) (hunit : ‖(m : ℝ) • v‖^2 = 1)
    (hfirst : ∀ n : ℕ, 0 < n → 1 + Real.cos (n*x) ≠ 0 → 1 ≤ ‖(n : ℝ) • v‖^2) :
    m = 2 := by
  have hmm : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hshort : ‖v‖^2 < 1 := by
    simp [norm_smul, mul_pow] at hunit
    by_contra! hn
    nlinarith [mul_nonneg (sq_nonneg (m:ℝ)) (sub_nonneg.mpr hn), sq_nonneg ((m:ℝ)-2)]
  have he : 1+Real.cos x = 0 := by
    by_contra h
    exact hshort.not_ge (by simpa using hfirst 1 one_pos (by simpa using h))
  have hh := hfirst 2 (by decide) (by norm_num [double_visibility he])
  simp [norm_smul, mul_pow] at hh hunit
  by_contra hm'
  have hm3 : (3:ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
  nlinarith [mul_nonneg (sq_nonneg (m:ℝ)) (sub_nonneg.mpr hh), sq_nonneg ((m:ℝ)-3)]

#print axioms pattern_isometry_of_match
#print axioms first_visible_multiple_le_two
end XrayMath.Pdf
