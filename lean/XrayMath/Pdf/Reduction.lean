import XrayMath.Pdf.Shells

/-! Planar Gauss reduction. Minimize the sum of squared norms among generating pairs.
This gives size reduction without implementing the Euclidean algorithm. -/
namespace XrayMath.Pdf
open scoped RealInnerProductSpace

def Generates (b : Cell) (p q : Plane) : Prop :=
  ∀ x, x ∈ lattice b ↔ ∃ i j : ℤ, i • p + j • q = x

theorem basis_generates (b : Cell) : Generates b (b 0) (b 1) := by
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := (b.mem_span_iff_repr_mem ℤ x).mp hx 0
    obtain ⟨j,hj⟩ := (b.mem_span_iff_repr_mem ℤ x).mp hx 1
    change (i:ℝ) = _ at hi
    change (j:ℝ) = _ at hj
    refine ⟨i,j,?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, hi, hj]
    simpa only [Fin.sum_univ_two] using b.sum_repr x
  · rintro ⟨i,j,rfl⟩
    exact (lattice b).add_mem ((lattice b).smul_mem i (Submodule.subset_span ⟨0,rfl⟩))
      ((lattice b).smul_mem j (Submodule.subset_span ⟨1,rfl⟩))

namespace Generates
variable {b : Cell} {p q : Plane}

theorem mem (h : Generates b p q) : p ∈ lattice b ∧ q ∈ lattice b :=
  ⟨(h _).mpr ⟨1,0,by simp⟩, (h _).mpr ⟨0,1,by simp⟩⟩

theorem swap (h : Generates b p q) : Generates b q p := by
  intro x
  rw [h]
  constructor <;> rintro ⟨i,j,rfl⟩ <;> exact ⟨j,i,add_comm ..⟩

theorem neg_right (h : Generates b p q) : Generates b p (-q) := by
  intro x
  rw [h]
  constructor <;> rintro ⟨i,j,rfl⟩ <;> exact ⟨i,-j,by simp⟩

theorem sub_right (h : Generates b p q) : Generates b p (q-p) := by
  intro x
  rw [h]
  constructor
  · rintro ⟨i,j,rfl⟩
    exact ⟨i+j,j,by rw [add_smul, smul_sub]; abel⟩
  · rintro ⟨i,j,rfl⟩
    exact ⟨i-j,j,by rw [sub_smul, smul_sub]; abel⟩

end Generates

private noncomputable def energy (x : Plane × Plane) := ‖x.1‖^2 + ‖x.2‖^2

private lemma minimum_basis_energy (b : Cell) :
    ∃ p q, Generates b p q ∧ ∀ u v, Generates b u v → energy (p,q) ≤ energy (u,v) := by
  let T := energy (b 0,b 1)
  let S := {x : Plane × Plane | Generates b x.1 x.2 ∧ energy x ≤ T}
  have hf : S.Finite := by
    refine ((finite_sublevel b 0 T).prod (finite_sublevel b 0 T)).subset ?_
    intro x hx
    obtain ⟨hg,he⟩ := hx
    obtain ⟨hp,hq⟩ := hg.mem
    exact ⟨⟨hp,by simpa only [add_zero] using (le_add_of_nonneg_right (sq_nonneg ‖x.2‖)).trans he⟩,
      ⟨hq,by simpa only [add_zero] using (le_add_of_nonneg_left (sq_nonneg ‖x.1‖)).trans he⟩⟩
  obtain ⟨⟨p,q⟩,⟨hp,hT⟩,hmin⟩ := Set.exists_min_image S energy hf
    ⟨(b 0,b 1),basis_generates b,le_rfl⟩
  refine ⟨p,q,hp,fun u v h => ?_⟩
  by_cases he : energy (u,v) ≤ T
  · exact hmin _ ⟨h,he⟩
  · exact hT.trans (le_of_not_ge he)

/-- Every planar lattice admits generators with reduced binary norm form
A i² + B i j + C j², where 0 ≤ B ≤ A ≤ C. -/
theorem exists_reduced_generators (b : Cell) :
    ∃ p q, Generates b p q ∧ 0 ≤ ⟪p,q⟫ ∧ 2*⟪p,q⟫ ≤ ‖p‖^2 ∧ ‖p‖^2 ≤ ‖q‖^2 := by
  obtain ⟨u,v,hg,hm⟩ := minimum_basis_energy b
  have ordered : ∃ p q, Generates b p q ∧ ‖p‖^2 ≤ ‖q‖^2 ∧ energy (p,q) = energy (u,v) := by
    rcases le_total (‖u‖^2) (‖v‖^2) with h | h
    · exact ⟨u,v,hg,h,rfl⟩
    · exact ⟨v,u,hg.swap,h,add_comm ..⟩
  obtain ⟨p,q,h,hpq,hE⟩ := ordered
  have acute : ∃ r, Generates b p r ∧ 0 ≤ ⟪p,r⟫ ∧ ‖r‖ = ‖q‖ := by
    rcases le_or_gt 0 ⟪p,q⟫ with ha | ha
    · exact ⟨q,h,ha,rfl⟩
    · exact ⟨-q,h.neg_right,by simpa using ha.le,norm_neg _⟩
  obtain ⟨r,hr,ha,hn⟩ := acute
  refine ⟨p,r,hr,ha,?_,by rwa [hn]⟩
  have he := hm p (r-p) hr.sub_right
  rw [← hE] at he
  simp only [energy, ← hn, sub_eq_add_neg, norm_add_sq_real, inner_neg_right,
    norm_neg] at he
  linarith [real_inner_comm p r]

#print axioms exists_reduced_generators
end XrayMath.Pdf
