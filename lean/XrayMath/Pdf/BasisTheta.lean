import XrayMath.Pdf.Shells
import XrayMath.Pdf.ThetaLattice

open scoped RealInnerProductSpace
open Real
namespace XrayMath.Pdf
noncomputable section

private def baseSq (b : Cell) := ‖b 0‖^2
private def shear (b : Cell) := ⟪b 0,b 1⟫ / baseSq b
private def perp (b : Cell) := b 1 - shear b • b 0
private def heightSq (b : Cell) := ‖perp b‖^2

/-- Area of the basis parallelogram, computed as base times perpendicular height. -/
def cellArea (b : Cell) := √(baseSq b) * √(heightSq b)

private lemma base_pos (b : Cell) : 0 < baseSq b := sq_pos_of_pos (norm_pos_iff.mpr (b.ne_zero 0))

private lemma height_pos (b : Cell) : 0 < heightSq b := by
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro h
  have e := congrArg (fun z => b.repr z 1) (sub_eq_zero.mp h)
  simp at e

theorem cellArea_pos (b : Cell) : 0 < cellArea b :=
  mul_pos (sqrt_pos.mpr (base_pos b)) (sqrt_pos.mpr (height_pos b))

private lemma orthog (b : Cell) : ⟪b 0, perp b⟫ = 0 := by
  rw [perp, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  unfold shear baseSq
  field_simp [(b.ne_zero 0)]
  ring

private lemma expand (b : Cell) (x : Plane) :
    b.repr x 0 • b 0 + b.repr x 1 • b 1 = x := by simpa only [Fin.sum_univ_two] using b.sum_repr x

private lemma expand_orthog (b : Cell) (x : Plane) :
    (b.repr x 0 + shear b * b.repr x 1) • b 0 + b.repr x 1 • perp b = x := by
  rw [← expand b x]
  simp [perp, add_smul, smul_smul, mul_comm, sub_eq_add_neg,
    add_comm, add_left_comm, add_assoc]

private lemma sq_direct (b : Cell) (x : Plane) :
    ‖x‖^2 = (b.repr x 0 + shear b * b.repr x 1)^2 * baseSq b +
      (b.repr x 1)^2 * heightSq b := by
  conv_lhs => rw [← expand_orthog b x, norm_add_sq_real]
  simp [real_inner_smul_left, real_inner_smul_right, orthog, norm_smul, baseSq, heightSq, mul_pow]

private lemma sq_pairings (b : Cell) (x : Plane) :
    ‖x‖^2 = ⟪x,b 0⟫^2 / baseSq b + (⟪x,b 1⟫ - shear b * ⟪x,b 0⟫)^2 / heightSq b := by
  have hp : ⟪x,b 1⟫ - shear b * ⟪x,b 0⟫ = ⟪x,perp b⟫ := by rw [perp, inner_sub_right, real_inner_smul_right]
  rw [hp, sq_direct b x]
  conv in ⟪x,b 0⟫ => rw [← expand_orthog b x]
  conv in ⟪x,perp b⟫ => rw [← expand_orthog b x]
  simp only [inner_add_left, real_inner_smul_left, orthog, (real_inner_comm (b 0) (perp b)).trans
    (orthog b), real_inner_self_eq_norm_sq, mul_zero, zero_add, add_zero]
  field_simp [(base_pos b).ne', (height_pos b).ne']
  unfold baseSq heightSq
  ring

private def indices (b : Cell) : lattice b ≃ ℤ × ℤ :=
  (b.restrictScalars ℤ).equivFun.toEquiv.trans (finTwoArrowEquiv ℤ)

private lemma fst_index (b : Cell) (z : lattice b) :
    ((indices b z).1 : ℝ) = b.repr z 0 := b.restrictScalars_repr_apply ℤ z 0
private lemma snd_index (b : Cell) (z : lattice b) :
    ((indices b z).2 : ℝ) = b.repr z 1 := b.restrictScalars_repr_apply ℤ z 1

private lemma dual_eval (b : Cell) (k v : Plane) :
    ⟪k,v⟫ = (reciprocal b).repr k 0 * b.repr v 0 + (reciprocal b).repr k 1 * b.repr v 1 := by
  conv_lhs => rw [← expand (reciprocal b) k, inner_add_left]
  simp only [real_inner_smul_left, inner_reciprocal]

private lemma dual_sq (b : Cell) (k : Plane) :
    ‖k‖^2 = ((reciprocal b).repr k 0)^2 / baseSq b +
    ((reciprocal b).repr k 1 - shear b * (reciprocal b).repr k 0)^2 / heightSq b := by
  rw [sq_pairings b k, dual_eval b k (b 0), dual_eval b k (b 1)]
  simp

/-- The squared cell area is the determinant of the Euclidean Gram matrix. -/
theorem cellArea_sq (b : Cell) :
    cellArea b ^ 2 = ‖b 0‖^2 * ‖b 1‖^2 - ⟪b 0,b 1⟫^2 := by
  rw [cellArea, mul_pow, sq_sqrt (base_pos b).le, sq_sqrt (height_pos b).le]
  unfold heightSq perp
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (b 0) (b 1), norm_smul]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs, shear, baseSq]
  field_simp [(b.ne_zero 0)]
  ring

/-- In the cycles convention reciprocal cell area is the inverse direct cell area. -/
theorem reciprocal_area (b : Cell) : cellArea (reciprocal b) * cellArea b = 1 := by
  let r := reciprocal b
  have h₀ := dual_sq b (r 0)
  have h₁ := dual_sq b (r 1)
  have h₂ := dual_sq b (r 0 + r 1)
  simp [r] at h₀ h₁
  rw [norm_add_sq_real, h₀, h₁] at h₂
  simp [r] at h₂
  have hi : ⟪r 0,r 1⟫ = -(shear b) / heightSq b := by
    change _ + 2 * ⟪r 0,r 1⟫ + _ = _ at h₂
    field_simp [(height_pos b).ne', (base_pos b).ne'] at h₂ ⊢
    apply mul_left_cancel₀ (base_pos b).ne'
    linear_combination h₂ / 2
  have he : (cellArea r * cellArea b)^2 = 1^2 := by
    rw [mul_pow, cellArea_sq, h₀, h₁, hi, cellArea, mul_pow,
      sq_sqrt (base_pos b).le, sq_sqrt (height_pos b).le]
    field_simp [(base_pos b).ne', (height_pos b).ne']
    ring
  exact (sq_eq_sq₀ (mul_pos (cellArea_pos r) (cellArea_pos b)).le zero_le_one).mp he

private lemma gaussian_split (a b x y : ℝ) :
    gaussian a x * gaussian b y = (exp (-π * (x^2*a + y^2*b)) : ℝ) := by
  unfold gaussian
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

private def directTerm (b : Cell) (v : Plane) (τ : ℝ) (p : ℤ × ℤ) :=
  gaussian (τ * baseSq b) (p.1 + b.repr v 0 + shear b * (p.2 + b.repr v 1)) *
    gaussian (τ * heightSq b) (p.2 + b.repr v 1)

private lemma directTerm_index (b : Cell) (v : Plane) (τ : ℝ) (z : lattice b) :
    directTerm b v τ (indices b z) = (exp (-π*τ*‖(z:Plane)+v‖^2) : ℂ) := by
  rw [directTerm, gaussian_split, fst_index, snd_index, sq_direct b]
  simp only [map_add, Finsupp.add_apply]
  congr 2
  ring

theorem summable_shifted_gaussian (b : Cell) (v : Plane) {τ : ℝ} (hτ : 0 < τ) :
    Summable fun z : lattice b => exp (-π*τ*‖(z:Plane)+v‖^2) := by
  apply Complex.summable_ofReal.mp
  rw [← funext (directTerm_index b v τ)]
  change Summable (directTerm b v τ ∘ indices b)
  apply (indices b).summable_iff.mpr
  unfold directTerm
  simpa only [directTerm, phase, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using
    summable_gaussian_plane (mul_pos hτ (base_pos b)) (mul_pos hτ (height_pos b)) (shear b)
      (b.repr v 0) (b.repr v 1) (fun _ => 0)

/-- Gaussian Poisson summation for an arbitrary real planar basis and translation,
with reciprocal frequencies in cycles per unit length. -/
theorem shifted_theta_lattice (b : Cell) (v : Plane) {τ : ℝ} (hτ : 0 < τ) :
    (∑' z : lattice b, (exp (-π * τ * ‖(z : Plane)+v‖^2) : ℂ)) =
    (1 / ((τ * cellArea b : ℝ) : ℂ)) *
    ∑' k : lattice (reciprocal b), (exp (-π / τ * ‖(k : Plane)‖^2) : ℂ) * phase ⟪(k : Plane),v⟫ := by
  let A := baseSq b
  let H := heightSq b
  let X := b.repr v 0
  let Y := b.repr v 1
  let direct (p : ℤ × ℤ) := gaussian (τ*A) (p.1+X+shear b*(p.2+Y)) * gaussian (τ*H) (p.2+Y)
  let dual (p : ℤ × ℤ) := gaussian (τ*A)⁻¹ p.1 * gaussian (τ*H)⁻¹ (p.2-shear b*p.1) *
    phase (p.1*X+p.2*Y)
  have hd (z : lattice b) : direct (indices b z) = (exp (-π*τ*‖(z:Plane)+v‖^2) : ℂ) :=
    directTerm_index b v τ z
  have hk (k : lattice (reciprocal b)) : dual (indices (reciprocal b) k) =
      (exp (-π/τ*‖(k:Plane)‖^2) : ℂ) * phase ⟪(k:Plane),v⟫ := by
    dsimp only [dual]
    rw [gaussian_split, fst_index, snd_index, dual_sq b, dual_eval b]
    unfold X Y A H
    congr 3
    ring
  have scale : √(τ*A) * √(τ*H) = τ * cellArea b := by
    rw [sqrt_mul hτ.le, sqrt_mul hτ.le]
    unfold cellArea A H
    linear_combination √(baseSq b) * √(heightSq b) * Real.sq_sqrt hτ.le
  rw [← funext hd, ← funext hk, (indices b).tsum_eq, (indices (reciprocal b)).tsum_eq]
  have h := theta_plane (mul_pos hτ (base_pos b)) (mul_pos hτ (height_pos b)) (shear b) X Y
  convert h using 2
  push_cast
  exact congrArg (fun a : ℂ => 1/a) (by exact_mod_cast scale.symm)

#print axioms reciprocal_area
#print axioms shifted_theta_lattice
end
end XrayMath.Pdf
