import Mathlib

/-! Shifted Gaussian inversion in triangular lattice coordinates. -/

namespace XrayMath.Pdf
open Real Complex

noncomputable def gaussian (a x : ℝ) : ℂ := (Real.exp (-π * x^2 * a) : ℝ)
noncomputable def phase (x : ℝ) : ℂ := Complex.exp (2 * π * I * x)

private lemma gaussian_eq (a x : ℝ) :
    gaussian a x = Complex.exp (-π * (x : ℂ)^2 * a) := by
  simp [gaussian, Complex.ofReal_exp]

/-- Simultaneous translation and modulation of a one-dimensional Gaussian. -/
theorem theta_shift_twist {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    (∑' n : ℤ, gaussian a (n+x) * phase (y*(n+x))) =
    (1 / (√a : ℂ)) * ∑' k : ℤ, gaussian a⁻¹ (k-y) * phase (k*x) := by
  let b : ℂ := -(a*x : ℝ) + I*y
  let c : ℂ := -π * a * (x : ℂ)^2 + 2 * π * I * y * x
  have h := Complex.tsum_exp_neg_quadratic (a := (a : ℂ)) (by simpa using ha) b
  have hl (n : ℤ) : gaussian a (n+x) * phase (y*(n+x)) =
      Complex.exp c * Complex.exp (-π * (a : ℂ) * n^2 + 2*π*b*n) := by
    simp only [gaussian_eq, phase, ← Complex.exp_add, b, c]
    push_cast
    congr 1
    ring
  have hn : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hr (k : ℤ) : gaussian a⁻¹ (k-y) * phase (k*x) =
      Complex.exp c * Complex.exp (-π / a * (k + I*b)^2) := by
    simp only [gaussian_eq, phase, ← Complex.exp_add, b, c]
    push_cast
    congr 1
    field_simp
    ring_nf
    simp [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
  have hs : (√a : ℂ) = (a : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha.le]
    push_cast
    rfl
  simp only [hl, hr, tsum_mul_left, hs, h]
  ring

private lemma norm_gaussian (a x : ℝ) : ‖gaussian a x‖ = Real.exp (-π * x^2 * a) := by
  rw [gaussian, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma summable_gaussian (a x : ℝ) (ha : 0 < a) :
    Summable fun n : ℤ => ‖gaussian a (n+x)‖ := by
  simpa only [norm_gaussian] using (HurwitzZeta.hasSum_int_evenKernel x ha).summable

private lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase, mul_add, Complex.exp_add]

/-- Absolute summability in a sheared basis, also with any unitary phase. -/
theorem summable_gaussian_plane {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c x y : ℝ)
    (angle : ℤ × ℤ → ℝ) :
    Summable fun p : ℤ × ℤ => gaussian a (p.1+x+c*(p.2+y)) *
      gaussian b (p.2+y) * phase (angle p) := by
  let d := min (a/2) (b/(1+2*c^2))
  have hpos : 0 < 1+2*c^2 := by positivity
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hd₁ : 2*d ≤ a := by linarith [min_le_left (a/2) (b/(1+2*c^2))]
  have hd₂ : d*(1+2*c^2) ≤ b := (le_div_iff₀ hpos).mp (min_le_right ..)
  have bound (u v : ℝ) : d*u^2 + d*v^2 ≤ a*(u+c*v)^2+b*v^2 := by
    nlinarith [mul_nonneg hd.le (sq_nonneg (u+2*c*v)),
      mul_nonneg (sub_nonneg.mpr hd₁) (sq_nonneg (u+c*v)),
      mul_nonneg (sub_nonneg.mpr hd₂) (sq_nonneg v)]
  have h := summable_mul_of_summable_norm
    ((summable_gaussian d x hd).norm) ((summable_gaussian d y hd).norm)
  apply h.of_norm_bounded
  intro p
  simp only [norm_mul, norm_gaussian, norm_phase, mul_one, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (bound (p.1+x) (p.2+y)))]

set_option maxHeartbeats 800000 in
/-- Inversion for every shifted positive definite binary form in completed-square
coordinates. Parameters a,b incorporate the Gaussian scale; c is arbitrary shear
and x,y are the fractional basis coordinates of the shift. -/
theorem theta_plane {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c x y : ℝ) :
    (∑' p : ℤ × ℤ, gaussian a (p.1+x+c*(p.2+y)) * gaussian b (p.2+y)) =
    (1 / (√a * √b : ℂ)) * ∑' q : ℤ × ℤ, gaussian a⁻¹ q.1 *
      gaussian b⁻¹ (q.2-c*q.1) * phase (q.1*x+q.2*y) := by
  have phase_zero : phase 0 = 1 := by simp [phase]
  have hdir := summable_gaussian_plane ha hb c x y (fun _ => 0)
  simp only [phase_zero, mul_one] at hdir
  have hrec := (summable_gaussian_plane (inv_pos.mpr hb) (inv_pos.mpr ha) (-c) 0 0
    (fun p => (p.2:ℝ)*x+p.1*y)).prod_symm
  simp only [add_zero, neg_mul, ← sub_eq_add_neg] at hrec
  let middle (k n : ℤ) := gaussian a⁻¹ k * gaussian b (n+y) * phase (k*(x+c*(n+y)))
  have hm : Summable (Function.uncurry middle) := by
    apply (summable_mul_of_summable_norm (f := fun k : ℤ => ‖gaussian a⁻¹ k‖)
      (g := fun n : ℤ => ‖gaussian b (n+y)‖)
      (by simpa using (summable_gaussian _ 0 (inv_pos.mpr ha)).norm)
      (summable_gaussian b y hb).norm).of_norm_bounded
    intro p
    simp [Function.uncurry, middle, norm_phase]
  have row (n : ℤ) : (∑' m : ℤ, gaussian a (m+x+c*(n+y)) * gaussian b (n+y)) =
      (1 / (√a : ℂ)) * ∑' k : ℤ, middle k n := by
    have h := theta_shift_twist ha (x+c*(n+y)) 0
    simp only [zero_mul, phase_zero, mul_one, sub_zero] at h
    simp only [add_assoc, tsum_mul_right, h, middle]
    rw [show (fun k : ℤ => gaussian a⁻¹ k * gaussian b (n+y) * phase (k*(x+c*(n+y)))) =
        (fun k : ℤ => (gaussian a⁻¹ k * phase (k*(x+c*(n+y)))) * gaussian b (n+y)) by
          funext; ring, tsum_mul_right]
    ring
  have col (k : ℤ) : (∑' n : ℤ, middle k n) =
      (1 / (√b : ℂ)) * ∑' l : ℤ, gaussian a⁻¹ k * gaussian b⁻¹ (l-c*k) *
        phase (k*x+l*y) := by
    have h := theta_shift_twist hb y (c*k)
    have hf (n : ℤ) : middle k n = (gaussian a⁻¹ k * phase (k*x)) *
        (gaussian b (n+y) * phase ((c*k)*(n+y))) := by
      unfold middle
      rw [show (k:ℝ)*(x+c*(n+y)) = k*x+(c*k)*(n+y) by ring, phase_add]
      ring
    have hg (l : ℤ) : gaussian a⁻¹ k * gaussian b⁻¹ (l-c*k) * phase (k*x+l*y) =
        (gaussian a⁻¹ k * phase (k*x)) * (gaussian b⁻¹ (l-c*k) * phase (l*y)) := by
      rw [phase_add]; ring
    simp only [hf, hg, tsum_mul_left, h]
    ring
  have hrec' : Summable fun q : ℤ × ℤ => gaussian a⁻¹ q.1 *
      gaussian b⁻¹ (q.2-c*q.1) * phase (q.1*x+q.2*y) := by
    apply hrec.congr
    intro p
    dsimp
    ring
  rw [hdir.tsum_prod, ← hdir.tsum_comm, hrec'.tsum_prod]
  simp only [row, tsum_mul_left, hm.tsum_comm, col]
  simp only [one_div, mul_inv_rev]
  ring

#print axioms theta_plane
end XrayMath.Pdf
