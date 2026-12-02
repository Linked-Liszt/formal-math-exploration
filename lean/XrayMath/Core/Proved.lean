import XrayMath.Core.Statement

namespace XrayMath.Core
noncomputable section
open Matrix
open scoped Matrix

theorem maskLaws {I : Type*} [Fintype I] [DecidableEq I] (M : I → Prop) [DecidablePred M] :
    MaskLaws M := by
  refine ⟨fun y => funext fun i => by simp [crop, extend, i.property], ?_, ?_, ?_⟩
  · intro x i
    by_cases h : M i <;> simp [extend, crop, h]
  · intro x y
    rw [← Fintype.sum_subtype_add_sum_subtype M]
    simp [crop, extend, Subtype.property]
    exact Finset.sum_eq_zero fun i _ => dif_neg i.property
  · intro x
    exact (Fintype.sum_subtype_add_sum_subtype M _).symm

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ E] [FiniteDimensional ℂ H]

theorem leastSquaresGain (A : E →ₗ[ℂ] H) {s : ℝ} (hs : 0 < s) : LeastSquaresGain A s := by
  intro lower z e fit
  have h := lower z
  rw [LinearMap.adjoint_inner_right] at h
  change _ ≤ RCLike.re (inner ℂ (A z) (A z)) at h
  rw [← norm_sq_eq_re_inner] at h
  have hz : s * ‖z‖ ≤ ‖A z‖ := by
    rw [← mul_pow] at h
    exact le_of_sq_le_sq h (norm_nonneg _)
  rw [le_div_iff₀ hs, mul_comm]
  rw [fit] at hz
  exact hz.trans ((LinearMap.range A).norm_starProjection_apply_le e)

theorem gainAttained (A : E →ₗ[ℂ] H) {s : ℝ} (hs : 0 < s) (v : E) : GainAttained A s v := by
  intro hv ha
  refine ⟨A v, norm_pos_iff.mp (ha ▸ hs), ?_, by rw [hv, ha, div_self hs.ne']⟩
  exact ((LinearMap.range A).starProjection_eq_self_iff.mpr ⟨v,rfl⟩).symm

/-- The last singular value of a nonempty finite domain supplies both the
uniform lower bound and a unit direction attaining it. -/
theorem smallestSingular (A : E →ₗ[ℂ] H) {n : ℕ} (hn : Module.finrank ℂ E = n+1) :
    (∀ x, A.singularValues n * ‖x‖ ≤ ‖A x‖) ∧
    (∃ v, ‖v‖ = 1 ∧ ‖A v‖ = A.singularValues n) := by
  let sym := A.isSymmetric_adjoint_comp_self
  let b := sym.eigenvectorBasis hn
  have expansion (x : E) : ‖A x‖^2 = ∑ i : Fin (n+1), sym.eigenvalues hn i * ‖b.repr x i‖^2 := by
    have pair := b.repr.inner_map_map x ((A.adjoint ∘ₗ A) x)
    rw [EuclideanSpace.inner_eq_star_dotProduct, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K] at pair
    apply Complex.ofReal_injective
    change _ = (Complex.ofReal ‖A x‖)^2 at pair
    rw [Complex.ofReal_pow, ← pair, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    change b.repr ((A.adjoint ∘ₗ A) x) i * star (b.repr x i) = _
    rw [sym.eigenvectorBasis_apply_self_apply hn, Complex.ofReal_mul, Complex.sq_norm,
      Complex.normSq_eq_conj_mul_self, Complex.star_def]
    dsimp only [b]; ac_rfl
  constructor
  · intro x
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, expansion, ← b.repr.norm_map x, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← A.sq_singularValues_fin hn i]
    exact pow_le_pow_left₀ (A.singularValues_nonneg _) (A.singularValues_antitone (by omega : i.val ≤ n)) 2
  · let i := Fin.last n
    refine ⟨b i, b.orthonormal.1 i, ?_⟩
    have e := sym.apply_eigenvectorBasis hn i
    have h := congrArg (fun y => inner ℂ (b i) y) e
    change inner ℂ (b i) (A.adjoint (A (b i))) = inner ℂ (b i) ((sym.eigenvalues hn i : ℂ) • b i) at h
    rw [LinearMap.adjoint_inner_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h
    rw [← A.sq_singularValues_fin hn i] at h
    change (Complex.ofReal ‖A (b i)‖)^2 = Complex.ofReal (A.singularValues i.val ^ 2) * (Complex.ofReal 1)^2 at h
    simp only [Complex.ofReal_one, one_pow, mul_one, ← Complex.ofReal_pow, Complex.ofReal_inj] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (A.singularValues_nonneg n)).mp h

#print axioms smallestSingular
section Fourier
variable {G : Type*} [Fintype G] [AddCommGroup G]
private theorem scale_sq : scale G * scale G = (Fintype.card G : ℂ) := by
  unfold scale
  exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (Fintype.card G))

private theorem scale_ne : scale G ≠ 0 := by
  unfold scale
  exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos (α := G)))).ne'

private theorem star_scale : star (scale G) = scale G := by simp [scale, Complex.star_def]

theorem fourierGram [DecidableEq G] :
    (fourier (G := G))ᴴ * (fourier (G := G)) = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourier]
  have term (χ : AddChar G ℂ) :
      star (χ (-x) / scale G) * (χ (-y) / scale G) = χ (x-y) / (Fintype.card G : ℂ) := by
    rw [star_div₀, star_scale, Complex.star_def, ← AddChar.map_neg_eq_conj, neg_neg,
      div_mul_div_comm, scale_sq, sub_eq_add_neg, AddChar.map_add_eq_mul]
  simp only [term, ← Finset.sum_div, AddChar.sum_apply_eq_ite, sub_eq_zero, Matrix.one_apply]
  split_ifs <;> simp [Fintype.card_ne_zero]

private theorem energy_dot {I : Type*} [Fintype I] (x : I → ℂ) :
    (energy x : ℂ) = star x ⬝ᵥ x := by
  simp [energy, dotProduct, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, Complex.star_def]

theorem parseval [DecidableEq G] (x : G → ℂ) : energy (fourier *ᵥ x) = energy x := by
  apply Complex.ofReal_injective
  rw [energy_dot, energy_dot, star_mulVec, dotProduct_mulVec, vecMul_vecMul, fourierGram, vecMul_one]

private def raw (x : G → ℂ) (χ : AddChar G ℂ) := ∑ n, χ (-n) * x n

private theorem coefficient (x : G → ℂ) (χ : AddChar G ℂ) :
    (fourier *ᵥ x) χ = raw x χ / scale G := by
  simp only [Matrix.mulVec, dotProduct, fourier, raw, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem raw_correlation (x : G → ℂ) (χ : AddChar G ℂ) :
    raw (correlation x) χ = raw x χ * star (raw x χ) := by
  unfold raw correlation
  simp only [Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  apply Fintype.sum_equiv (Equiv.subLeft n)
  intro d
  simp only [Equiv.subLeft_apply, Complex.star_def, ← AddChar.map_neg_eq_conj, neg_neg]
  rw [show -d = -n + (n-d) by abel, AddChar.map_add_eq_mul]
  ring

theorem wienerKhinchin (x : G → ℂ) (χ : AddChar G ℂ) :
    (fourier *ᵥ correlation x) χ = scale G * (‖(fourier *ᵥ x) χ‖ ^ 2 : ℝ) := by
  rw [coefficient, coefficient, raw_correlation, Complex.sq_norm, Complex.normSq_eq_conj_mul_self,
    ← Complex.star_def, star_div₀, star_scale]
  field_simp [scale_ne (G := G)]

theorem fourierLaws [DecidableEq G] [DecidableEq (AddChar G ℂ)] : FourierLaws (G := G) :=
  ⟨fourierGram, (Matrix.mul_eq_one_comm_of_card_eq G (AddChar G ℂ) ℂ AddChar.card_eq.symm).mp fourierGram,
    parseval, wienerKhinchin⟩
end Fourier

#print axioms maskLaws
#print axioms leastSquaresGain
#print axioms gainAttained
#print axioms fourierGram
#print axioms parseval
#print axioms wienerKhinchin
#print axioms fourierLaws
end
end XrayMath.Core
