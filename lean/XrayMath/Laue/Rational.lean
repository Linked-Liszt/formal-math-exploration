import XrayMath.Laue.Frame

namespace XrayMath.Laue
noncomputable section
open Matrix

/-- A rational-linear functional commutes with multiplication by an integer column. -/
private theorem project_column (f : ℝ →ₗ[ℚ] ℚ) (M : Matrix I I ℝ) (h : I → ℤ) (i : I) :
    (f ((M.mulVec (castIndex h)) i) : ℝ) =
    ((M.map (fun x => (f x : ℝ))).mulVec (castIndex h)) i := by
  have term (j : I) : f (M i j * (h j : ℝ)) = f (M i j) * (h j : ℚ) := by
    simpa [Algebra.smul_def, mul_comm] using f.map_smul ((h j : ℚ)) (M i j)
  simp [mulVec, dotProduct, castIndex, term]

theorem rational_result : RationalFrameTarget := by
  intro H M hdet hf hmaps
  obtain ⟨i,j,hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra! z
    have : M = 0 := Matrix.ext fun i j => z i j
    simp [this] at hdet
  obtain ⟨f,hfij⟩ := Module.Projective.exists_dual_eq_one ℚ hij
  let Q := M.map f
  let P := Q.map (Rat.castHom ℝ)
  let A := M.toLinearEquiv' (M.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hdet))
  have hx : P.toLin' ∈ solutions (castIndex '' H) A := by
    rintro _ ⟨h,hh,rfl⟩
    obtain ⟨k,s,hs⟩ := hmaps h hh
    by_cases hz : s = 0
    · refine ⟨0,funext fun l => ?_⟩
      change ((M.map (fun x => (f x : ℝ))).mulVec (castIndex h)) l = _
      rw [← project_column,hs,hz]
      simp
    · refine ⟨(f s : ℝ) / s,funext fun l => ?_⟩
      change ((M.map (fun x => (f x : ℝ))).mulVec (castIndex h)) l =
        ((f s : ℝ) / s) * (M.mulVec (castIndex h)) l
      rw [← project_column,hs]
      have term : f (s * (k l : ℝ)) = f s * (k l : ℚ) := by
        simpa [Algebra.smul_def, mul_comm] using f.map_smul ((k l : ℚ)) s
      simp [Pi.smul_apply, smul_eq_mul,castIndex,term]
      field_simp
  obtain ⟨t,ht⟩ := solution_scalar hf hx
  have hp : P = t • M := Matrix.toLin'.injective (by simpa [A] using ht)
  have hn : t ≠ 0 := by
    intro z
    have he := congrFun (congrFun hp i) j
    simp [P,Q,Matrix.map_apply,hfij,z] at he
  refine ⟨t⁻¹,Q,?_⟩
  change M = t⁻¹ • P
  simp [hp,hn]

theorem cubic_result : CubicTarget := by
  intro M ho hd ⟨c,Q,hM⟩
  let q : ℚ := ∑ i, Q i 0 * Q i 0
  have sq : c^2 * (q : ℝ) = 1 := by
    have he := congrFun (congrFun ho 0) 0
    rw [hM] at he
    simpa [q, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.map_apply, pow_two, mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm] using he
  have cube : c^3 * (Q.det : ℝ) = 1 := by
    simpa [hM, Matrix.det_smul, Rat.cast_det] using hd
  have hc : c ≠ 0 := by intro hz; simp [hz] at sq
  have hdq : (Q.det : ℝ) ≠ 0 := by intro hz; simp [hz] at cube
  have he : c = ((q / Q.det : ℚ) : ℝ) := by
    rw [Rat.cast_div,eq_div_iff hdq]
    apply mul_left_cancel₀ (pow_ne_zero 2 hc)
    nlinarith only [sq,cube]
  refine ⟨(q / Q.det) • Q,?_⟩
  rw [hM,he]
  ext i j
  simp [Matrix.map_apply]

/-- After writing a relative rotation in lattice coordinates, this is the
positive similarity-scale criterion for membership in SOS. -/
theorem similarity_iff_explains_frame (H : Set (I → ℤ)) (M : Matrix I I ℝ)
    (hdet : M.det ≠ 0) (hf : HasFrame (castIndex '' H)) :
    (∀ h ∈ H, ∃ k : I → ℤ, ∃ s : ℝ, M.mulVec (castIndex h) = s • castIndex k) ↔
    ∃ a : ℝ, 0 < a ∧ ∃ K : Matrix I I ℤ, a • M = K.map (Int.castRingHom ℝ) := by
  constructor
  · intro explains
    obtain ⟨c,Q,hM⟩ := rational_result H M hdet hf explains
    have hc : c ≠ 0 := by intro z; simp [hM,z] at hdet
    obtain ⟨d,integ⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors ℤ) (fun ij : I × I => Q ij.1 ij.2)
    choose k hk using integ
    let K : Matrix I I ℤ := fun i j => k (i,j)
    have hd : (d.val : ℝ) ≠ 0 := by exact_mod_cast (nonZeroDivisors.ne_zero d.prop)
    let a : ℝ := d.val / c
    have he : a • M = K.map (Int.castRingHom ℝ) := by
      ext i j
      have hq : (K i j : ℚ) = d.val * Q i j := by
        simpa [K,zsmul_eq_mul] using hk (i,j)
      have hr : (K i j : ℝ) = (d.val : ℝ) * (Q i j : ℝ) := by exact_mod_cast hq
      simp [hM,Matrix.map_apply,a,hr, hc, ← mul_assoc]
    rcases lt_or_gt_of_ne (div_ne_zero hd hc) with hn|hp
    · refine ⟨-a,neg_pos.mpr hn,-K,?_⟩
      rw [neg_smul,he]
      ext i j
      simp [Matrix.map_apply]
    · exact ⟨a,hp,K,he⟩
  · rintro ⟨a,ha,K,he⟩ h _
    refine ⟨K.mulVec h,a⁻¹,?_⟩
    have hm : M = a⁻¹ • K.map (Int.castRingHom ℝ) := by rw [← he,inv_smul_smul₀ ha.ne']
    rw [hm,Matrix.smul_mulVec]
    congr 1
    funext i
    exact ((Int.castRingHom ℝ).map_mulVec K h i).symm

end
end XrayMath.Laue
