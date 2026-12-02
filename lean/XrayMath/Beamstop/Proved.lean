import XrayMath.Beamstop.Statement
import XrayMath.Core.Proved

namespace XrayMath.Beamstop
noncomputable section
open Matrix XrayMath.Core
open scoped Matrix ComplexOrder
variable {G K : Type*} [AddCommGroup G] [Fintype G] [Fintype K] [DecidableEq G] [DecidableEq K]
variable (k : K ≃ AddChar G ℂ) (D : Finset G) (B : Finset K)

/-- Applying the submatrix is literally Fourier transformation after zero
extension, followed by reading the selected detector rows. -/
theorem blockAction (x : D → ℂ) (j : B) :
    (block k D B *ᵥ x) j = (Core.fourier *ᵥ extend (· ∈ D) x) (k j.val) := by
  have h := (maskLaws (fun i => i ∈ D)).2.2.1
    (fun i => star (Core.fourier (k j.val) i)) x
  rw [show Subtype.fintype (fun i => i ∈ D) = Finset.Subtype.fintype D from Subsingleton.elim _ _] at h
  simpa only [crop, star_star, Matrix.mulVec, dotProduct, block, Matrix.submatrix_apply] using h.symm

#print axioms blockAction
theorem complement : Complement k D B := by
  let A := block k D Bᶜ
  let T := block k D B
  have gram : Aᴴ * A + Tᴴ * T = 1 := by
    ext i j
    let f (χ : AddChar G ℂ) := star (Core.fourier χ i.val) * Core.fourier χ j.val
    change (∑ a : ↥Bᶜ, f (k a.val)) + (∑ a : B, f (k a.val)) = _
    rw [Finset.sum_coe_sort Bᶜ (fun a => f (k a)), Finset.sum_coe_sort B (fun a => f (k a)),
      Finset.sum_compl_add_sum, k.sum_comp]
    have h := congrArg (fun U : Matrix G G ℂ => U i.val j.val) (fourierGram (G := G))
    change (∑ χ, f χ) = (1 : Matrix D D ℂ) i j
    change (∑ χ, f χ) = (1 : Matrix G G ℂ) i.val j.val at h
    rw [h]; simp only [Matrix.one_apply, Subtype.val_inj]
  have h := eq_sub_of_add_eq gram
  refine ⟨h, fun z => ?_⟩
  change A *ᵥ z = 0 ↔ (Tᴴ * T) *ᵥ z = z
  rw [← Matrix.conjTranspose_mul_self_mulVec_eq_zero A, h, Matrix.sub_mulVec,
    Matrix.one_mulVec, sub_eq_zero, eq_comm]

private theorem normGram {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] (U : Matrix J I ℂ) (x : EuclideanSpace ℂ I) :
      ((‖U.toEuclideanLin x‖^2 : ℝ) : ℂ) = star (⇑x) ⬝ᵥ ((Uᴴ*U) *ᵥ ⇑x) := by
    rw [EuclideanSpace.norm_sq_eq]
    change (↑(energy (U *ᵥ ⇑x)) : ℂ) = _
    simp only [energy, Complex.ofReal_sum, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    change star (U *ᵥ ⇑x) ⬝ᵥ (U *ᵥ ⇑x) = _
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, dotProduct_mulVec]

theorem energySplit (x : EuclideanSpace ℂ D) :
    ‖(block k D Bᶜ).toEuclideanLin x‖^2 + ‖(block k D B).toEuclideanLin x‖^2 = ‖x‖^2 := by
  let A := block k D Bᶜ
  let T := block k D B
  have gram : Aᴴ*A + Tᴴ*T = 1 := (eq_sub_iff_add_eq.mp (complement k D B).1)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, normGram A x, normGram T x, ← dotProduct_add, ← Matrix.add_mulVec, gram,
    Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]

theorem recovery {s : ℝ} (hs : 0 < s) : Recovery k D B s := by
  intro lower witness
  let A := (block k D Bᶜ).toEuclideanLin
  let T := (block k D B).toEuclideanLin.toContinuousLinearMap
  obtain ⟨v,hv,ha⟩ := witness
  have fitBound : LeastSquaresGain A s := leastSquaresGain A hs
  have hz := fitBound (fun z => by
    rw [LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    simpa [mul_pow, ← Complex.ofReal_pow] using
      (sq_le_sq₀ (mul_nonneg hs.le (norm_nonneg z)) (norm_nonneg (A z))).mpr (lower z))
  have energyV := energySplit k D B v
  rw [hv, ha] at energyV
  have op : ‖T‖ = ‖T v‖ := by
    apply le_antisymm
    · apply T.opNorm_le_bound (norm_nonneg _)
      intro x
      apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hx := energySplit k D B x
      have low := (sq_le_sq₀ (mul_nonneg hs.le (norm_nonneg x)) (norm_nonneg (A x))).mpr (lower x)
      change ‖A x‖^2 + ‖T x‖^2 = _ at hx
      change s^2 + ‖T v‖^2 = _ at energyV
      nlinarith [congrArg (fun a : ℝ => a * ‖x‖^2) energyV]
    · simpa [hv] using T.le_opNorm v
  refine ⟨fun z e fit => ⟨hz z e fit, ?_⟩, ?_⟩
  · calc ‖T z‖ ≤ ‖T‖ * ‖z‖ := T.le_opNorm z
         _ ≤ ‖T‖ * (‖e‖ / s) := mul_le_mul_of_nonneg_left (hz z e fit) (norm_nonneg _)
         _ = _ := by ring
  · obtain ⟨e, he, fit, tight⟩ := gainAttained A hs v hv ha
    refine ⟨v, e, he, fit, tight, ?_⟩
    change ‖T v‖ = ‖T‖ * ‖e‖ / s
    rw [mul_div_assoc, ← tight, hv, mul_one, op]

theorem singleLag : SingleLag k B := by
  intro x
  let o : ↥({0} : Finset G) := ⟨0, by simp⟩
  have h (j : ↥({0} : Finset G)) : j = o := Subtype.ext (Finset.mem_singleton.mp j.property)
  have oneSum {R : Type} [AddCommMonoid R] (f : ↥({0} : Finset G) → R) : ∑ j, f j = f o :=
    Finset.sum_eq_single_of_mem o (Finset.mem_univ _) (fun j _ hn => (hn (h j)).elim)
  have hs : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [energy, Matrix.mulVec, dotProduct, oneSum, block, Matrix.submatrix_apply,
    Core.fourier, o, neg_zero, AddChar.map_zero_eq_one, scale, norm_mul, norm_div, norm_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow,
    one_pow, Real.sq_sqrt hs.le, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

/-- The square of the Frobenius norm of a flat Fourier block bounds its energy gain. -/
theorem fractionBound (labels : K → AddChar G ℂ) : FractionBound labels D B := by
  intro x
  have hs : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have row (b : B) : ‖(block labels D B *ᵥ x) b‖^2 ≤ D.card / (Fintype.card G : ℝ) * energy x := by
    let u := block labels D B b
    have tri := norm_sum_le Finset.univ (fun i => u i * x i)
    simp only [norm_mul] at tri
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖x i‖)
    have w (i : D) : ‖u i‖^2 = 1/(Fintype.card G : ℝ) := by
      simp [u, block, Core.fourier, scale, norm_div, AddChar.norm_apply, div_pow, Real.sq_sqrt hs.le]
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at cs
    exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr tri).trans (by simpa [energy, div_eq_mul_inv] using cs)
  simpa [energy, mul_div_assoc, mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun b _ => row b)

/-- If no pair of supported object coordinates differs by d, its lag is zero. -/
theorem correlationSupport (x : G → ℂ) (S : Finset G) (hx : ∀ i ∉ S, x i = 0)
    (d : G) (hd : ∀ a ∈ S, ∀ b ∈ S, a-b ≠ d) : correlation x d = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ S
  · have ho : i-d ∉ S := fun hc => hd i hi (i-d) hc (by abel)
    simp [hx _ ho]
  · simp [hx _ hi]

theorem sevenExact (r : ℕ) (hr : r ≤ 2) (x : ↥({0} : Finset (ZMod 7)) → ℂ) :
    energy (block AddChar.zmodAddEquiv {0} (sevenMask r) *ᵥ x) =
    ((2*r+1 : ℕ) / (7 : ℝ)) * energy x := by
  have hcard : (sevenMask r).card = 2*r+1 := by interval_cases r <;> decide
  simpa [hcard, ZMod.card] using singleLag AddChar.zmodAddEquiv.toEquiv (sevenMask r) x

/-- Prime length 17, object at 0 and 1; all three centred stops admit a
positive certified gap, even the five-frequency stop. -/
theorem seventeenBound (r : ℕ) (hr : r ≤ 2) :
    let D : Finset (ZMod 17) := {-1,0,1}
    let B := Finset.univ.filter fun j : ZMod 17 => j.val ≤ r ∨ 17-j.val ≤ r
    ∀ x, energy (block AddChar.zmodAddEquiv D B *ᵥ x) ≤
      ((2*r+1 : ℕ)*3 / (17 : ℝ)) * energy x := by
  intro D B x
  have hd : D.card = 3 := by decide
  have hb : B.card = 2*r+1 := by dsimp [B]; interval_cases r <;> decide
  simpa [hd, hb, ZMod.card] using fractionBound D B AddChar.zmodAddEquiv x

def gridCharacter (j : ZMod 16 × ZMod 16) : AddChar (ZMod 16 × ZMod 16) ℂ :=
  (AddChar.zmodAddEquiv j.1).compAddMonoidHom (AddMonoidHom.fst _ _) +
  (AddChar.zmodAddEquiv j.2).compAddMonoidHom (AddMonoidHom.snd _ _)

theorem gridLabels : Function.Bijective gridCharacter := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, AddChar.card_eq.symm⟩
  intro a b h
  apply Prod.ext
  · apply AddChar.zmodAddEquiv.injective
    ext t
    simpa [gridCharacter, AddChar.add_apply] using DFunLike.congr_fun h (t,0)
  · apply AddChar.zmodAddEquiv.injective
    ext t
    simpa [gridCharacter, AddChar.add_apply] using DFunLike.congr_fun h (0,t)

/-- The 5 × 5 lag domain is exactly the cyclic difference set of a corner
object of width three in each direction. -/
theorem cornerDifferences (d : ZMod 16 × ZMod 16) :
    d ∈ square16 2 ↔ ∃ a b : ZMod 16 × ZMod 16,
      (a.1.val < 3 ∧ a.2.val < 3) ∧ (b.1.val < 3 ∧ b.2.val < 3) ∧ a-b = d := by
  have axis : ∀ t : ZMod 16, (t.val ≤ 2 ∨ 16-t.val ≤ 2) ↔
      ∃ a b : ZMod 16, a.val < 3 ∧ b.val < 3 ∧ a-b = t := by decide
  simp only [square16, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, axis]
  constructor
  · rintro ⟨⟨a,b,ha,hb,h⟩,⟨c,e,hc,he,h'⟩⟩
    exact ⟨(a,c),(b,e),⟨ha,hc⟩,⟨hb,he⟩,Prod.ext h h'⟩
  · rintro ⟨a,b,ha,hb,rfl⟩
    exact ⟨⟨a.1,b.1,ha.1,hb.1,rfl⟩,⟨a.2,b.2,ha.2,hb.2,rfl⟩⟩

#print axioms cornerDifferences
theorem squareBound (x : ↥(square16 2) → ℂ) :
    energy (block gridCharacter (square16 2) (square16 1) *ᵥ x) ≤ (225/256 : ℝ)*energy x := by
  have ha : (square16 2).card = 25 := by rw [square16, Finset.card_product]; decide
  have hb : (square16 1).card = 9 := by rw [square16, Finset.card_product]; decide
  have h := fractionBound (square16 2) (square16 1) gridCharacter x
  norm_num [ha, hb, Fintype.card_prod, ZMod.card] at h
  exact h

theorem constantInvisible :
    let D : Finset (ZMod 7) := Finset.univ
    let B : Finset (ZMod 7) := {0}
    ∃ x : D → ℂ, x ≠ 0 ∧ block AddChar.zmodAddEquiv D Bᶜ *ᵥ x = 0 := by
  intro D B
  refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨0, Finset.mem_univ _⟩), ?_⟩
  funext j
  have hj : j.val ≠ 0 := Finset.mem_singleton.not.mp (Finset.mem_compl.mp j.property)
  have hc : (AddChar.zmodAddEquiv j.val : AddChar (ZMod 7) ℂ) ≠ 0 := fun h => hj (AddChar.zmodAddEquiv.injective (h.trans (map_zero _).symm))
  change (∑ i : ↥(Finset.univ : Finset (ZMod 7)), Core.fourier (AddChar.zmodAddEquiv j.val) i.val * 1) = 0
  rw [Finset.sum_coe_sort Finset.univ (fun i => Core.fourier (AddChar.zmodAddEquiv j.val) i * 1)]
  simp only [Core.fourier, mul_one, ← Finset.sum_div]
  have negSum : (∑ i : ZMod 7, (AddChar.zmodAddEquiv j.val) (-i)) = ∑ i, (AddChar.zmodAddEquiv j.val) i :=
    Equiv.sum_comp (Equiv.neg (ZMod 7)) (fun i => (AddChar.zmodAddEquiv j.val) i)
  rw [negSum, AddChar.sum_eq_ite]
  rw [if_neg hc, zero_div]

theorem noInvisibleLag :
    Function.Injective (block k D Bᶜ).mulVec ↔
    ¬ ∃ z : D → ℂ, z ≠ 0 ∧ ((block k D B)ᴴ * block k D B) *ᵥ z = z := by
  change Function.Injective (block k D Bᶜ).mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  simp only [Matrix.mulVecLin_apply, ← (complement k D B).2]
  grind

/-- For injective data, project onto the fitted range, then recover the
unique error. Both gains are attained at the last right singular vector. -/
theorem spectralRecovery {n : ℕ} (hd : D.card = n+1)
    (hinj : Function.Injective (block k D Bᶜ).toEuclideanLin) :
    let A := (block k D Bᶜ).toEuclideanLin
    let T := (block k D B).toEuclideanLin.toContinuousLinearMap
    let s := A.singularValues n
    0 < s ∧ (∀ e, ∃! z, A z = A.range.starProjection e) ∧
    (∀ z e, A z = A.range.starProjection e → ‖z‖ ≤ ‖e‖/s ∧ ‖T z‖ ≤ ‖T‖*‖e‖/s) ∧
    ∃ z e, e ≠ 0 ∧ A z = A.range.starProjection e ∧ ‖z‖ = ‖e‖/s ∧ ‖T z‖ = ‖T‖*‖e‖/s := by
  intro A T s
  have rank : Module.finrank ℂ (EuclideanSpace ℂ D) = n+1 := by simpa using hd
  have hs : 0 < s := A.injective_iff_forall_lt_finrank_singularValues_pos.mp hinj n (by omega)
  have h := smallestSingular A rank
  refine ⟨hs, fun e => ?_, recovery k D B hs h.1 h.2⟩
  obtain ⟨z,hz⟩ := A.range.starProjection_apply_mem e
  exact ⟨z,hz,fun _ h' => hinj (h'.trans hz.symm)⟩

/-- Turn any upper bound on missing energy into two directly usable noise
budgets. q bounds the fraction of input energy falling on the beamstop. -/
theorem budget {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (bound : ∀ x, energy (block k D B *ᵥ x) ≤ q * energy x)
    (z : EuclideanSpace ℂ D) (e : EuclideanSpace ℂ ↥Bᶜ)
    (fit : (block k D Bᶜ).toEuclideanLin z = (block k D Bᶜ).toEuclideanLin.range.starProjection e) :
    ‖z‖ ≤ ‖e‖ / Real.sqrt (1-q) ∧
    ‖(block k D B).toEuclideanLin z‖ ≤ Real.sqrt (q/(1-q)) * ‖e‖ := by
  let A := (block k D Bᶜ).toEuclideanLin
  let T := (block k D B).toEuclideanLin
  have hb : ‖T z‖^2 ≤ q*‖z‖^2 := by
    simpa only [EuclideanSpace.norm_sq_eq, T, Matrix.toLpLin_apply, WithLp.ofLp_toLp, energy] using bound (⇑z)
  have split : ‖A z‖^2 + ‖T z‖^2 = ‖z‖^2 := energySplit k D B z
  have hfit : ‖A z‖ ≤ ‖e‖ := fit ▸ A.range.norm_starProjection_apply_le e
  have hs := Real.sqrt_pos.mpr (sub_pos.mpr hq1)
  have low : ‖z‖ ≤ ‖e‖ / Real.sqrt (1-q) := by
    rw [le_div_iff₀ hs]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hq1.le)]
    nlinarith [(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hfit]
  refine ⟨low, ?_⟩
  rw [Real.sqrt_div hq, div_mul_eq_mul_div, mul_comm (Real.sqrt q)]
  calc ‖T z‖ ≤ Real.sqrt q * ‖z‖ := by
         apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
         rwa [mul_pow, Real.sq_sqrt hq]
       _ ≤ _ := by convert mul_le_mul_of_nonneg_left low (Real.sqrt_nonneg q) using 1 <;> ring

/-- Exact missing/measured squared gain at prime length seven. Any noiseless
perturbation in the range realizes equality, since there is just one lag. -/
theorem sevenGain (r : ℕ) (hr : r ≤ 2) (z : EuclideanSpace ℂ ↥({0} : Finset (ZMod 7))) :
    let B := sevenMask r
    let k := (AddChar.zmodAddEquiv : ZMod 7 ≃+ AddChar (ZMod 7) ℂ).toEquiv
    let A := (block k {0} Bᶜ).toEuclideanLin
    let T := (block k {0} B).toEuclideanLin
    let b : ℝ := 2*r+1
    ‖z‖^2 = 7/(7-b)*‖A z‖^2 ∧ ‖T z‖^2 = b/(7-b)*‖A z‖^2 := by
  intro B k A T b
  have missing : ‖T z‖^2 = b/7*‖z‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change energy (block AddChar.zmodAddEquiv {0} (sevenMask r) *ᵥ ⇑z) = b / 7 * energy (⇑z)
    have h := sevenExact r hr (⇑z)
    push_cast at h
    exact h
  have both : ‖A z‖^2 + ‖T z‖^2 = ‖z‖^2 := energySplit k {0} B z
  have hb : b < 7 := by
    dsimp [b]
    have : (r : ℝ) ≤ 2 := by exact_mod_cast hr
    linarith
  constructor <;> field_simp [(sub_pos.mpr hb).ne'] <;> nlinarith [congrArg (fun a : ℝ => b*a) both,
    congrArg (fun a : ℝ => b*a) missing]

/-- A 3 × 3 central stop on the 16 × 16 detector. These are certified upper
bounds; the SVD table in the results folder estimates the sharp values. -/
theorem squareGain (z : EuclideanSpace ℂ ↥(square16 2)) (e : EuclideanSpace ℂ ↥(square16 1)ᶜ)
    (fit : (block gridCharacter (square16 2) (square16 1)ᶜ).toEuclideanLin z =
      (block gridCharacter (square16 2) (square16 1)ᶜ).toEuclideanLin.range.starProjection e) :
    ‖z‖ ≤ ‖e‖ / Real.sqrt (31/256) ∧
    ‖(block gridCharacter (square16 2) (square16 1)).toEuclideanLin z‖ ≤ Real.sqrt (225/31)*‖e‖ := by
  have h := budget (Equiv.ofBijective gridCharacter gridLabels) (square16 2) (square16 1)
    (q := 225/256) (by norm_num) (by norm_num) squareBound z e fit
  norm_num at h ⊢
  exact h

#print axioms sevenGain
#print axioms squareGain
/-- Continuation asks only for missing entries. Equality of both measured and
missing entries already forces equality of the supported lag arrays. -/
theorem missingDetermined :
    (∀ x y, block k D Bᶜ *ᵥ x = block k D Bᶜ *ᵥ y →
      block k D B *ᵥ x = block k D B *ᵥ y) ↔
    ¬ ∃ z : D → ℂ, z ≠ 0 ∧ ((block k D B)ᴴ * block k D B) *ᵥ z = z := by
  rw [← noInvisibleLag]
  let A := block k D Bᶜ
  let T := block k D B
  have gram : Aᴴ*A + Tᴴ*T = 1 := eq_sub_iff_add_eq.mp (complement k D B).1
  constructor
  · intro det x y measured
    have missing := det x y measured
    change A *ᵥ x = A *ᵥ y at measured
    change T *ᵥ x = T *ᵥ y at missing
    calc x = (Aᴴ*A + Tᴴ*T) *ᵥ x := by rw [gram, Matrix.one_mulVec]
         _ = (Aᴴ*A + Tᴴ*T) *ᵥ y := by
           simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, measured, missing]
         _ = y := by rw [gram, Matrix.one_mulVec]
  · intro hinj x y h
    rw [hinj h]

theorem emptyMask (x : EuclideanSpace ℂ D) :
    ‖(block k D (∅ : Finset K)ᶜ).toEuclideanLin x‖ = ‖x‖ ∧
    ‖(block k D (∅ : Finset K)).toEuclideanLin x‖ = 0 := by
  have hz : (block k D (∅ : Finset K)).toEuclideanLin x = 0 := Subsingleton.elim _ _
  have h := energySplit k D ∅ x
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h, by rw [hz, norm_zero]⟩

#print axioms missingDetermined
#print axioms emptyMask
#print axioms spectralRecovery
#print axioms noInvisibleLag
#print axioms budget
#print axioms correlationSupport
#print axioms sevenExact
#print axioms seventeenBound
#print axioms gridLabels
#print axioms squareBound
#print axioms constantInvisible
#print axioms complement
#print axioms energySplit
#print axioms recovery
#print axioms singleLag
#print axioms fractionBound
end
end XrayMath.Beamstop
