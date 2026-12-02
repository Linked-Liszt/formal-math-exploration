import Mathlib

namespace Rainbow

/-- A positive observation at one spot excludes the alternative scales outside its band list. -/
def fits {S D : Type*} (bands : D → Set S) (data : Set D) (s : S) :=
  ∀ d ∈ data, s ∈ bands d

/-- Every rival needs an excluding observation, possibly a different one for each rival. -/
theorem unique_iff_separated {S D : Type*} (prior : Set S) (bands : D → Set S)
    (data : Set D) {s : S} (hp : s ∈ prior) (hs : fits bands data s) :
    {x ∈ prior | fits bands data x} = {s} ↔
      ∀ x ∈ prior, x ≠ s → ∃ d ∈ data, x ∉ bands d := by
  classical
  constructor
  · intro h x hx hne
    by_contra! hall
    have hm : x ∈ {y ∈ prior | fits bands data y} := ⟨hx, hall⟩
    rw [h] at hm
    exact hne hm
  · intro h
    ext x
    constructor
    · rintro ⟨hx, hfit⟩
      by_contra hne
      obtain ⟨d, hd, hd'⟩ := h x hx hne
      exact hd' (hfit d hd)
    · rintro rfl
      exact ⟨hp, hs⟩

/-- Sufficient endpoint certificate for complete coverage by a finite band map.
The inputs l and h are in reciprocal-energy coordinates. -/
theorem cover_of_extends {ι : Type*} (bands : Finset ι) (l h : ι → ℝ) {A B : ℝ}
    (anchor : ∃ i ∈ bands, l i ≤ A ∧ A ≤ h i)
    (extend : ∀ i ∈ bands, A ≤ h i → h i < B →
      ∃ j ∈ bands, l j ≤ h i ∧ h i < h j) :
    ∀ x ∈ Set.Icc A B, ∃ i ∈ bands, l i ≤ x ∧ x ≤ h i := by
  classical
  intro x hx
  by_contra missing
  obtain ⟨i, hi, hli, hAi⟩ := anchor
  have stop (j) (hj : j ∈ bands) (hlj : l j ≤ x) : h j < x := by
    by_contra! above
    exact missing ⟨j, hj, hlj, above⟩
  let below := bands.filter (fun j => h j < x)
  have hi' : i ∈ below := Finset.mem_filter.mpr ⟨hi, stop i hi (hli.trans hx.1)⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image below h ⟨i, hi'⟩
  obtain ⟨hmb, hmx⟩ := Finset.mem_filter.mp hm
  obtain ⟨j, hj, hlj, hstep⟩ := extend m hmb (hAi.trans (hmax i hi')) (hmx.trans_le hx.2)
  have hj' : j ∈ below := Finset.mem_filter.mpr ⟨hj, stop j hj (hlj.trans hmx.le)⟩
  exact (not_lt_of_ge (hmax j hj')) hstep

#print axioms cover_of_extends
#print axioms unique_iff_separated
end Rainbow
