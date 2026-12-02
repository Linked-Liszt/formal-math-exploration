import XrayMath.Pdf.Statement

open scoped RealInnerProductSpace
namespace XrayMath.Pdf

noncomputable section

/-- Squared norms through any real cutoff occur at only finitely many sites. -/
theorem finite_sublevel (b : Cell) (v : Plane) (T : ℝ) :
    {x : Plane | x ∈ lattice b ∧ ‖x + v‖^2 ≤ T}.Finite := by
  refine (ZSpan.setFinite_inter b (Metric.isBounded_closedBall (x := -v) (r := T+1))).subset ?_
  intro x hx
  refine ⟨?_, hx.1⟩
  rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]
  nlinarith [hx.2, sq_nonneg (‖x+v‖-1)]

theorem shell_finite (b : Cell) (v : Plane) (t : ℝ) : (shell b v t).Finite :=
  (finite_sublevel b v t).subset fun _ h => ⟨h.1, h.2.le⟩

/-- The reciprocal basis represents the coordinate functionals by inner products. -/
def reciprocal (b : Cell) : Cell :=
  b.dualBasis.map (LinearMap.toContinuousLinearMap.trans
    (InnerProductSpace.toDual ℝ Plane).symm.toLinearEquiv)

theorem inner_reciprocal (b : Cell) (i : Fin 2) (x : Plane) :
    ⟪reciprocal b i, x⟫ = b.repr x i := by
  unfold reciprocal
  rw [Module.Basis.map_apply]
  exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).trans (b.dualBasis_apply i x)

theorem mem_lattice_iff_pairings (b : Cell) (x : Plane) :
    x ∈ lattice b ↔ ∀ q ∈ lattice (reciprocal b), ∃ n : ℤ, (n : ℝ) = ⟪q,x⟫ := by
  rw [lattice, b.mem_span_iff_repr_mem ℤ]
  constructor
  · intro h q hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨i, rfl⟩ := hq
      rw [inner_reciprocal]
      exact h i
    | zero => exact ⟨0, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨m, hm⟩ := hu
      obtain ⟨n, hn⟩ := hv
      exact ⟨m+n, by simp [inner_add_left, hm, hn]⟩
    | smul z u _ hu =>
      obtain ⟨n, hn⟩ := hu
      exact ⟨z*n, by simp [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hn]⟩
  · intro h i
    simpa [inner_reciprocal] using h (reciprocal b i) (Submodule.subset_span ⟨i,rfl⟩)

/-- Reciprocal shell sums are ordinary finite sums over actual Euclidean vectors. -/
def weight (b : Cell) (v : Plane) (t : ℝ) : ℝ :=
  ∑ q ∈ (shell_finite (reciprocal b) 0 t).toFinset, (1 + Real.cos (2*Real.pi*⟪q,v⟫))

theorem weight_zero (b : Cell) (v : Plane) : weight b v 0 = 2 := by
  classical
  have h : (shell_finite (reciprocal b) 0 0).toFinset = {0} := by
    ext x
    simp [shell]
    exact fun hx => hx ▸ (lattice (reciprocal b)).zero_mem
  norm_num [weight, h]

theorem weight_support_finite (b : Cell) (v : Plane) (T : ℝ) :
    {t | weight b v t ≠ 0 ∧ t ≤ T}.Finite := by
  refine ((finite_sublevel (reciprocal b) 0 T).image (fun x => ‖x+0‖^2)).subset ?_
  intro t ht
  obtain ⟨q,hq,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht.1
  have hq' := (shell_finite (reciprocal b) 0 t).mem_toFinset.mp hq
  exact ⟨q, ⟨hq'.1, hq'.2.le.trans ht.2⟩, hq'.2⟩

#print axioms shell_finite
#print axioms mem_lattice_iff_pairings
#print axioms weight_support_finite
end
end XrayMath.Pdf
