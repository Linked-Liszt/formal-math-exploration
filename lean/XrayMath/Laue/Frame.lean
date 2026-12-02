import XrayMath.Laue.Statement

namespace XrayMath.Laue
noncomputable section
open Module

/-- Coordinate equation obtained by expanding a spot in an eigenbasis. -/
theorem coordinate_scale (b : Basis I ℝ Vec) (A : Vec ≃ₗ[ℝ] Vec) (X : End3)
    (s : I → ℝ) (v : Vec) (t : ℝ)
    (cols : ∀ i, b.repr v i • X (b i) = b.repr v i • (s i • A (b i)))
    (hv : X v = t • A v) (i : I) (hi : b.repr v i ≠ 0) : s i = t := by
  have eq : (∑ j, (b.repr v j * s j) • b j) = t • v := by
    apply A.injective
    rw [map_sum, map_smul, ← hv]
    conv_rhs => rw [← b.sum_repr v, map_sum]
    simpa only [map_smul, ← mul_smul, b.sum_repr] using
      (Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => (cols j).symm)
  have := congrArg (fun w => b.repr w i) eq
  simpa [map_sum, Finsupp.finsetSum_apply, b.repr_self, Finsupp.single_apply,
    mul_comm, hi] using this

theorem solution_scalar {H A} (hf : HasFrame H) {X : End3} (hx : X ∈ solutions H A) :
    ∃ t : ℝ, X = t • A.toLinearMap := by
  obtain ⟨b,hb,v,hv,hfull⟩ := hf
  choose s hs using fun i => hx (b i) (hb i)
  obtain ⟨t,ht⟩ := hx v hv
  refine ⟨t,b.ext fun i => ?_⟩
  rw [hs, coordinate_scale b A X s v t (fun j => by rw [hs]) ht i (hfull i)]
  rfl

theorem frame_result : FrameTarget := by
  intro H A hf
  ext X
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hx
    obtain ⟨t,ht⟩ := solution_scalar hf hx
    exact ⟨t,ht.symm⟩
  · rintro ⟨t,rfl⟩ v hv
    exact ⟨t,rfl⟩

end
end XrayMath.Laue
