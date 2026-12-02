/-
Check file for results/magnetic-tomography-kernel (proving run R5, 2026-11-29). Not part of the library.
Check from lean/ with:  ./capped.sh -m 8G lake env lean ../results/magnetic-tomography-kernel/Check.lean

Contents
1. `MagTomo`: the XMCD datum of the unit radial field in a ball (and of its reversal) vanishes on every line;
   the chord statement; gradients of C¹ compactly supported potentials have zero data on every line; the
   hollow shell counterexample to the lead's rigidity statement as worded.
2. `MagTomo.Lattice`: a six-voxel lattice witness (vectors of length 5) with identical line sums along the nine
   lattice directions e_i, e_i ± e_j (kernel computation by `decide`); a body diagonal separates them.
3. `MagTomo.Dichroic`: linear-dichroic tomography per frequency: the two-tilt kernel tensor
   sym((a₁ × ξ)(a₂ × ξ)ᵀ); injectivity of three tilt series with H and V polarisation off ξ₂ = 0, ξ₀ = ξ₁ = 0.
No sorry, no native_decide, no axioms beyond propext, Classical.choice, Quot.sound.
-/
import Mathlib

/-!
# XMCD data of the radial hedgehog vanish on every line

`hedgehog R x = x / ‖x‖` inside the open ball of radius `R` (and `0` outside; Lean's `0⁻¹ = 0` gives `0`
at the centre). The XMCD datum of a field `m` on the line `t ↦ x₀ + t θ` is `∫ ⟪m (x₀ + t θ), θ⟫ dt`.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace MagTomo

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Unit radial field in the open ball of radius `R`, zero outside. -/
noncomputable def hedgehog (R : ℝ) (x : E3) : E3 := if ‖x‖ < R then ‖x‖⁻¹ • x else 0

/-- XMCD datum (line integral of the beam component) of `m` on the line through `x₀` with direction `θ`. -/
noncomputable def xmcd (m : E3 → E3) (x₀ θ : E3) : ℝ := ∫ t : ℝ, ⟪m (x₀ + t • θ), θ⟫

/-- Derivative of `t ↦ ‖x₀ + t θ‖` where the line does not pass through the origin. -/
theorem hasDerivAt_norm_line (x₀ θ : E3) (t : ℝ) (h : x₀ + t • θ ≠ 0) :
    HasDerivAt (fun s : ℝ => ‖x₀ + s • θ‖) (⟪x₀ + t • θ, θ⟫ / ‖x₀ + t • θ‖) t := by
  have hl : HasDerivAt (fun s : ℝ => x₀ + s • θ) θ t := by
    simpa using ((hasDerivAt_id t).smul_const θ).const_add x₀
  have hsq := hl.norm_sq
  have hpos : ‖x₀ + t • θ‖ ^ 2 ≠ 0 := by positivity
  have hs := hsq.sqrt hpos
  have e1 : (fun s : ℝ => √(‖x₀ + s • θ‖ ^ 2)) = fun s => ‖x₀ + s • θ‖ := by
    funext s; exact Real.sqrt_sq (norm_nonneg _)
  rw [e1, Real.sqrt_sq (norm_nonneg _)] at hs
  convert hs using 1
  have hn : ‖x₀ + t • θ‖ ≠ 0 := norm_ne_zero_iff.mpr h
  field_simp

/-- **One chord, plain calculus.** On a line that misses the origin, the integral of the beam component of
`x/‖x‖` between two parameters is the difference of the distances to the origin. -/
theorem integral_radial_line (x₀ θ : E3) (a b : ℝ) (hmiss : ∀ t : ℝ, x₀ + t • θ ≠ 0) :
    ∫ t in a..b, ⟪x₀ + t • θ, θ⟫ / ‖x₀ + t • θ‖ = ‖x₀ + b • θ‖ - ‖x₀ + a • θ‖ := by
  have hl : Continuous fun t : ℝ => x₀ + t • θ := continuous_const.add (continuous_id.smul continuous_const)
  have hc : Continuous fun t : ℝ => ⟪x₀ + t • θ, θ⟫ / ‖x₀ + t • θ‖ :=
    Continuous.div (hl.inner continuous_const) hl.norm (fun t => norm_ne_zero_iff.mpr (hmiss t))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => ‖x₀ + s • θ‖)
    (fun t _ => hasDerivAt_norm_line x₀ θ t (hmiss t)) (hc.intervalIntegrable a b)

/-- **The chord statement.** For a unit beam direction `θ`, a foot point `x₀ ⊥ θ` with `0 < ‖x₀‖ < R`
(a chord of the ball that misses the centre), the integral over the chord of the beam component of the
hedgehog `x/‖x‖` is zero. -/
theorem chord_integral_zero (x₀ θ : E3) (R : ℝ) (hθ : ‖θ‖ = 1) (hperp : ⟪x₀, θ⟫ = 0)
    (h0 : x₀ ≠ 0) (hR : ‖x₀‖ < R) :
    let h := √(R ^ 2 - ‖x₀‖ ^ 2)
    ∫ t in -h..h, ⟪x₀ + t • θ, θ⟫ / ‖x₀ + t • θ‖ = 0 := by
  intro h
  have hsq : ∀ t : ℝ, ‖x₀ + t • θ‖ ^ 2 = ‖x₀‖ ^ 2 + t ^ 2 := by
    intro t
    rw [@norm_add_sq_real, inner_smul_right, hperp, norm_smul, hθ, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hmiss : ∀ t : ℝ, x₀ + t • θ ≠ 0 := by
    intro t ht
    have := hsq t
    rw [ht, norm_zero] at this
    have : ‖x₀‖ ^ 2 = 0 := by nlinarith [sq_nonneg t, sq_nonneg ‖x₀‖]
    exact h0 (norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this))
  rw [integral_radial_line x₀ θ _ _ hmiss]
  have hnn : 0 ≤ R ^ 2 - ‖x₀‖ ^ 2 := by nlinarith [norm_nonneg x₀]
  have e : ∀ t : ℝ, t ^ 2 = R ^ 2 - ‖x₀‖ ^ 2 → ‖x₀ + t • θ‖ = R := by
    intro t ht
    have hR0 : 0 ≤ R := le_trans (norm_nonneg _) hR.le
    have := hsq t
    rw [ht] at this
    have h2 : ‖x₀ + t • θ‖ ^ 2 = R ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) hR0).mp h2
  rw [e h (Real.sq_sqrt hnn), e (-h) (by rw [neg_sq]; exact Real.sq_sqrt hnn)]
  ring

/-! ## Every line, the field extended by zero -/

theorem norm_hedgehog_le (R : ℝ) (x : E3) : ‖hedgehog R x‖ ≤ 1 := by
  unfold hedgehog
  split_ifs
  · rw [norm_smul, norm_inv, norm_norm]
    by_cases hx : ‖x‖ = 0
    · simp [hx]
    · rw [inv_mul_cancel₀ hx]
  · simp

theorem measurable_hedgehog (R : ℝ) : Measurable (hedgehog R) := by
  unfold hedgehog
  refine Measurable.ite (measurableSet_lt measurable_norm measurable_const) ?_ measurable_const
  exact (measurable_norm.inv).smul measurable_id

/-- The zero set of `‖x₀ + t θ‖² - R²` is finite when `θ ≠ 0`. -/
theorem finite_norm_eq (x₀ θ : E3) (R : ℝ) (hθ : θ ≠ 0) :
    {t : ℝ | ‖x₀ + t • θ‖ = R}.Finite := by
  classical
  let p : Polynomial ℝ := Polynomial.C (‖θ‖ ^ 2) * Polynomial.X ^ 2
    + Polynomial.C (2 * ⟪x₀, θ⟫) * Polynomial.X + Polynomial.C (‖x₀‖ ^ 2 - R ^ 2)
  have hev : ∀ t : ℝ, p.eval t = ‖θ‖ ^ 2 * t ^ 2 + 2 * ⟪x₀, θ⟫ * t + (‖x₀‖ ^ 2 - R ^ 2) := by
    intro t; simp [p]
  have hp : p ≠ 0 := by
    intro hp
    have e0 := hev 0; have e1 := hev 1; have e2 := hev (-1)
    rw [hp, Polynomial.eval_zero] at e0 e1 e2
    have : ‖θ‖ ^ 2 = 0 := by nlinarith
    exact hθ (norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this))
  apply (Polynomial.finite_setOfPred_isRoot hp).subset
  intro t ht
  simp only [mem_ofPred_eq] at ht ⊢
  rw [Polynomial.IsRoot, hev]
  have : ‖x₀ + t • θ‖ ^ 2 = R ^ 2 := by rw [ht]
  rw [@norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at this
  linarith

/-- **Every line.** The XMCD datum of the hedgehog (unit radial field in a ball, zero outside) vanishes on
every line in every direction, including lines through the centre and lines missing the ball. -/
theorem xmcd_hedgehog (R : ℝ) (x₀ θ : E3) : xmcd (hedgehog R) x₀ θ = 0 := by
  unfold xmcd
  by_cases hθ : θ = 0
  · simp [hθ]
  set f : ℝ → ℝ := fun t => ⟪hedgehog R (x₀ + t • θ), θ⟫ with hf
  have hθn : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  set T : ℝ := (‖x₀‖ + |R|) / ‖θ‖ + 1 with hT
  have hTpos : 0 < T := by positivity
  -- outside [-T, T] the line is outside the ball
  have hout : ∀ t : ℝ, T ≤ |t| → R < ‖x₀ + t • θ‖ := by
    intro t ht
    have h1 : |t| * ‖θ‖ - ‖x₀‖ ≤ ‖x₀ + t • θ‖ := by
      have := norm_sub_norm_le (t • θ) (-x₀)
      rw [norm_smul, Real.norm_eq_abs, norm_neg, sub_neg_eq_add, add_comm] at this
      linarith
    have h2 : T * ‖θ‖ = ‖x₀‖ + |R| + ‖θ‖ := by
      rw [hT]; field_simp
    have h3 : T * ‖θ‖ ≤ |t| * ‖θ‖ := mul_le_mul_of_nonneg_right ht hθn.le
    linarith [le_abs_self R]
  have hzero : ∀ t : ℝ, T ≤ |t| → f t = 0 := by
    intro t ht
    simp only [hf, hedgehog, if_neg (not_lt.mpr (hout t ht).le), inner_zero_left]
  -- reduce to [-T, T]
  have hred : ∫ t : ℝ, f t = ∫ t in (-T)..T, f t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    apply hzero
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [hred]
  -- potential along the line
  set g : ℝ → ℝ := fun t => min (‖x₀ + t • θ‖ - R) 0 with hg
  have hgT : g T = 0 := by
    simp only [hg]; exact min_eq_right (by linarith [hout T (by rw [abs_of_pos hTpos])])
  have hgmT : g (-T) = 0 := by
    simp only [hg]; exact min_eq_right (by linarith [hout (-T) (by rw [abs_neg, abs_of_pos hTpos])])
  set S : Set ℝ := {t | ‖x₀ + t • θ‖ = R} ∪ {t | x₀ + t • θ = 0} with hS
  have hScount : S.Countable := by
    apply Set.Countable.union (finite_norm_eq x₀ θ R hθ).countable
    apply Set.Subsingleton.countable
    intro t1 h1 t2 h2
    simp only [mem_ofPred_eq] at h1 h2
    have : (t1 - t2) • θ = 0 := by
      rw [sub_smul, ← add_sub_add_left_eq_sub (t1 • θ) (t2 • θ) x₀, h1, h2, sub_zero]
    rcases smul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hθ
  have hderiv : ∀ t ∈ Ioo (-T) T \ S, HasDerivAt g (f t) t := by
    intro t ht
    have hne : ‖x₀ + t • θ‖ ≠ R := fun h => ht.2 (Or.inl h)
    have hnz : x₀ + t • θ ≠ 0 := fun h => ht.2 (Or.inr h)
    have hcont : Continuous fun s : ℝ => ‖x₀ + s • θ‖ := by fun_prop
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- inside the ball
      have hev : g =ᶠ[𝓝 t] fun s => ‖x₀ + s • θ‖ - R := by
        filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hlt)] with s hs
        simp only [hg]; exact min_eq_left (by linarith)
      have hd := (hasDerivAt_norm_line x₀ θ t hnz).sub_const R
      have hft : f t = ⟪x₀ + t • θ, θ⟫ / ‖x₀ + t • θ‖ := by
        simp only [hf, hedgehog, if_pos hlt, real_inner_smul_left]; ring
      rw [hft]; exact hd.congr_of_eventuallyEq hev
    · -- outside the ball
      have hev : g =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hgt)] with s hs
        simp only [hg]; exact min_eq_right (by linarith)
      have hft : f t = 0 := by
        simp only [hf, hedgehog, if_neg (not_lt.mpr hgt.le), inner_zero_left]
      rw [hft]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  have hint : IntervalIntegrable f volume (-T) T := by
    have hmeas : Measurable f := by
      apply Measurable.inner _ measurable_const
      exact (measurable_hedgehog R).comp (by fun_prop)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    refine Integrable.mono' (integrableOn_const (C := ‖θ‖) (by simp)) hmeas.aestronglyMeasurable ?_
    refine Eventually.of_forall (fun t => ?_)
    calc ‖f t‖ ≤ ‖hedgehog R (x₀ + t • θ)‖ * ‖θ‖ := by
          simp only [hf, Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖θ‖ := mul_le_mul_of_nonneg_right (norm_hedgehog_le R _) (norm_nonneg _)
      _ = ‖θ‖ := one_mul _
  have hgc : ContinuousOn g (Icc (-T) T) := by
    apply Continuous.continuousOn; fun_prop
  rw [integral_eq_of_hasDerivAt_off_countable_of_le g f (by linarith) hScount hgc hderiv hint]
  rw [hgT, hgmT, sub_zero]

/-- The anti-hedgehog (radially inward) also has zero XMCD data on every line. -/
theorem xmcd_antihedgehog (R : ℝ) (x₀ θ : E3) : xmcd (fun x => -hedgehog R x) x₀ θ = 0 := by
  unfold xmcd
  simp only [inner_neg_left, integral_neg]
  have := xmcd_hedgehog R x₀ θ
  unfold xmcd at this
  rw [this, neg_zero]

/-- Both fields have unit length on the punctured open ball. -/
theorem norm_hedgehog (R : ℝ) (x : E3) (hx : x ≠ 0) (hR : ‖x‖ < R) :
    ‖hedgehog R x‖ = 1 ∧ ‖-hedgehog R x‖ = 1 := by
  have h1 : ‖hedgehog R x‖ = 1 := by
    simp only [hedgehog, if_pos hR, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  exact ⟨h1, by rw [norm_neg, h1]⟩

/-- The two fields are different at every point of the punctured ball. -/
theorem hedgehog_ne_anti (R : ℝ) (x : E3) (hx : x ≠ 0) (hR : ‖x‖ < R) :
    hedgehog R x ≠ -hedgehog R x := by
  intro h
  have h2 : hedgehog R x = 0 := by
    have : (2 : ℝ) • hedgehog R x = 0 := by rw [two_smul]; nth_rewrite 2 [h]; simp
    simpa using this
  have := (norm_hedgehog R x hx hR).1
  rw [h2, norm_zero] at this
  exact zero_ne_one this

/-! ## The general potential statement (C¹ potentials with compact support) -/

/-- The XMCD datum of the gradient of any `C¹` potential with compact support vanishes on every line. -/
theorem xmcd_gradient_zero (φ : E3 → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (x₀ θ : E3) : ∫ t : ℝ, fderiv ℝ φ (x₀ + t • θ) θ = 0 := by
  have hl : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x₀ + s • θ) θ t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const θ).const_add x₀
  have hd : ∀ t : ℝ, HasDerivAt (fun s => φ (x₀ + s • θ)) (fderiv ℝ φ (x₀ + t • θ) θ) t := by
    intro t
    exact ((hφ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t (hl t)
  by_cases hθ : θ = 0
  · simp [hθ]
  have hemb : Topology.IsClosedEmbedding fun s : ℝ => x₀ + s • θ :=
    (Homeomorph.addLeft x₀).isClosedEmbedding.comp (isClosedEmbedding_smul_left hθ)
  have hcomp : HasCompactSupport fun s : ℝ => φ (x₀ + s • θ) := hc.comp_isClosedEmbedding hemb
  have hcomp' : HasCompactSupport fun s : ℝ => fderiv ℝ φ (x₀ + s • θ) θ :=
    (hc.fderiv_apply (𝕜 := ℝ) θ).comp_isClosedEmbedding hemb
  have hcont : Continuous fun s : ℝ => φ (x₀ + s • θ) := hφ.continuous.comp (by fun_prop)
  have hcont' : Continuous fun s : ℝ => fderiv ℝ φ (x₀ + s • θ) θ :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp (by fun_prop)
  exact integral_eq_zero_of_hasDerivAt_of_integrable hd
    (hcont'.integrable_of_hasCompactSupport hcomp') (hcont.integrable_of_hasCompactSupport hcomp)

/-! ## The hollow shell: a counterexample to the lead's rigidity statement as worded

On the shell `R₁ ≤ ‖x‖ < R₂` the unit radial field is `hedgehog R₂ - hedgehog R₁`. Every flow line of it is a
radial segment from the inner sphere to the outer sphere, so it "leaves the sample in finite time in both
directions"; yet it and its reversal have identical (zero) data on every line. -/

theorem integrable_hedgehog_line (R : ℝ) (x₀ θ : E3) :
    Integrable (fun t : ℝ => ⟪hedgehog R (x₀ + t • θ), θ⟫) := by
  by_cases hθ : θ = 0
  · simp [hθ]
  have hθn : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  set T : ℝ := (‖x₀‖ + |R|) / ‖θ‖ + 1 with hT
  have hout : ∀ t : ℝ, T ≤ |t| → R < ‖x₀ + t • θ‖ := by
    intro t ht
    have h1 : |t| * ‖θ‖ - ‖x₀‖ ≤ ‖x₀ + t • θ‖ := by
      have := norm_sub_norm_le (t • θ) (-x₀)
      rw [norm_smul, Real.norm_eq_abs, norm_neg, sub_neg_eq_add, add_comm] at this
      linarith
    have h2 : T * ‖θ‖ = ‖x₀‖ + |R| + ‖θ‖ := by rw [hT]; field_simp
    have h3 : T * ‖θ‖ ≤ |t| * ‖θ‖ := mul_le_mul_of_nonneg_right ht hθn.le
    linarith [le_abs_self R]
  have hmeas : Measurable fun t : ℝ => ⟪hedgehog R (x₀ + t • θ), θ⟫ := by
    apply Measurable.inner _ measurable_const
    exact (measurable_hedgehog R).comp (by fun_prop)
  have hon : IntegrableOn (fun t : ℝ => ⟪hedgehog R (x₀ + t • θ), θ⟫) (Icc (-T) T) := by
    refine Integrable.mono' (integrableOn_const (C := ‖θ‖) (by simp)) hmeas.aestronglyMeasurable ?_
    refine Eventually.of_forall (fun t => ?_)
    calc ‖⟪hedgehog R (x₀ + t • θ), θ⟫‖ ≤ ‖hedgehog R (x₀ + t • θ)‖ * ‖θ‖ := by
          rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖θ‖ := mul_le_mul_of_nonneg_right (norm_hedgehog_le R _) (norm_nonneg _)
      _ = ‖θ‖ := one_mul _
  refine hon.integrable_of_forall_notMem_eq_zero (fun t ht => ?_)
  have hT' : T ≤ |t| := by
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with h | h
    · rw [abs_of_neg (by linarith [show (0:ℝ) < T by positivity])]; linarith
    · rw [abs_of_pos (by linarith [show (0:ℝ) < T by positivity])]; linarith
  simp only [hedgehog, if_neg (not_lt.mpr (hout t hT').le), inner_zero_left]

/-- Unit radial field on the shell `R₁ ≤ ‖x‖ < R₂`, zero elsewhere. -/
noncomputable def shell (R₁ R₂ : ℝ) (x : E3) : E3 := hedgehog R₂ x - hedgehog R₁ x

theorem shell_apply (R₁ R₂ : ℝ) (h : R₁ ≤ R₂) (x : E3) :
    shell R₁ R₂ x = if R₁ ≤ ‖x‖ ∧ ‖x‖ < R₂ then ‖x‖⁻¹ • x else 0 := by
  unfold shell hedgehog
  by_cases h1 : ‖x‖ < R₁
  · have h2 : ‖x‖ < R₂ := lt_of_lt_of_le h1 h
    simp [h1, h2, not_le.mpr h1]
  · by_cases h2 : ‖x‖ < R₂
    · simp [h1, h2, not_lt.mp h1]
    · simp [h1, h2]

theorem xmcd_shell (R₁ R₂ : ℝ) (x₀ θ : E3) :
    xmcd (shell R₁ R₂) x₀ θ = 0 ∧ xmcd (fun x => -shell R₁ R₂ x) x₀ θ = 0 := by
  have h : xmcd (shell R₁ R₂) x₀ θ = 0 := by
    unfold xmcd shell
    simp only [inner_sub_left]
    rw [integral_sub (integrable_hedgehog_line R₂ x₀ θ) (integrable_hedgehog_line R₁ x₀ θ)]
    have a := xmcd_hedgehog R₂ x₀ θ; have b := xmcd_hedgehog R₁ x₀ θ
    unfold xmcd at a b
    rw [a, b, sub_zero]
  refine ⟨h, ?_⟩
  unfold xmcd at h ⊢
  simp only [inner_neg_left, integral_neg, h, neg_zero]

theorem norm_shell (R₁ R₂ : ℝ) (h : R₁ ≤ R₂) (h0 : 0 < R₁) (x : E3) (hx : R₁ ≤ ‖x‖ ∧ ‖x‖ < R₂) :
    ‖shell R₁ R₂ x‖ = 1 := by
  rw [shell_apply R₁ R₂ h, if_pos hx, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (by linarith [hx.1])

end MagTomo


namespace MagTomo.Lattice

/-! ## A lattice witness: six voxels, unit-length-type vectors (length 5), identical line sums along nine
lattice directions.

Voxels are points of `ℤ³` (`ℤ × ℤ × ℤ`). A field is a function `ℤ³ → ℤ³`. The XMCD datum of a field `f`
on the lattice line through `x` with direction `d` is the sum of `f y ⬝ d` over the lattice points `y` of that
line. Both fields below vanish outside the six neighbours of the origin, so the datum is a finite sum over
those six points. -/

abbrev Z3 := ℤ × ℤ × ℤ

def dot (u v : Z3) : ℤ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def cross (u v : Z3) : Z3 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)

/-- The six neighbours of the origin. -/
def supp : Finset Z3 := {(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)}

/-- Inward-tilted field: `4 a + 3 w` with `w` the unit vector pointing to the origin and `a` a unit vector
perpendicular to it (a flux-closure circulation about the third axis on the in-plane neighbours). -/
def mIn (y : Z3) : Z3 :=
  if y = (1, 0, 0) then (-3, 4, 0) else if y = (-1, 0, 0) then (3, -4, 0)
  else if y = (0, 1, 0) then (-4, -3, 0) else if y = (0, -1, 0) then (4, 3, 0)
  else if y = (0, 0, 1) then (4, 0, -3) else if y = (0, 0, -1) then (4, 0, 3) else 0

/-- Outward-tilted field: `4 a - 3 w`. -/
def mOut (y : Z3) : Z3 :=
  if y = (1, 0, 0) then (3, 4, 0) else if y = (-1, 0, 0) then (-3, -4, 0)
  else if y = (0, 1, 0) then (-4, 3, 0) else if y = (0, -1, 0) then (4, -3, 0)
  else if y = (0, 0, 1) then (4, 0, 3) else if y = (0, 0, -1) then (4, 0, -3) else 0

/-- The nine lattice directions `e_i` and `e_i ± e_j`. -/
def dirs : Finset Z3 :=
  {(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1)}

/-- `y` lies on the lattice line `x + ℤ d` (for the nine directions this is `cross (y - x) d = 0`,
see `onLine_iff`). -/
def datum (f : Z3 → Z3) (d x : Z3) : ℤ :=
  ∑ y ∈ supp, if cross (y - x) d = 0 then dot (f y) d else 0

theorem mIn_eq_zero (y : Z3) (hy : y ∉ supp) : mIn y = 0 := by
  simp only [supp, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hy
  simp [mIn, h1, h2, h3, h4, h5, h6]

theorem mOut_eq_zero (y : Z3) (hy : y ∉ supp) : mOut y = 0 := by
  simp only [supp, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hy
  simp [mOut, h1, h2, h3, h4, h5, h6]

/-- For the nine directions, `cross v d = 0` means exactly that `v` is an integer multiple of `d`. -/
theorem onLine_iff (v d : Z3) (hd : d ∈ dirs) : cross v d = 0 ↔ ∃ k : ℤ, v = k • d := by
  obtain ⟨v1, v2, v3⟩ := v
  constructor
  · intro h
    simp only [cross, Prod.mk_eq_zero, Prod.ext_iff] at h
    simp only [dirs, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, Prod.fst_zero, Prod.snd_zero] at h ⊢
    · exact ⟨v1, by omega⟩
    · exact ⟨v2, by omega⟩
    · exact ⟨v3, by omega⟩
    · exact ⟨v1, by omega⟩
    · exact ⟨v1, by omega⟩
    · exact ⟨v1, by omega⟩
    · exact ⟨v1, by omega⟩
    · exact ⟨v2, by omega⟩
    · exact ⟨v2, by omega⟩
  · rintro ⟨k, hk⟩
    obtain ⟨d1, d2, d3⟩ := d
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl, rfl⟩ := hk
    simp only [cross, Prod.mk_eq_zero]
    refine ⟨by ring, by ring, by ring⟩

theorem cross_sub_add (y x y0 d : Z3) :
    cross (y - x) d = cross (y - y0) d + cross (y0 - x) d := by
  obtain ⟨a1, a2, a3⟩ := y; obtain ⟨b1, b2, b3⟩ := x; obtain ⟨c1, c2, c3⟩ := y0; obtain ⟨d1, d2, d3⟩ := d
  simp only [cross, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The datum only depends on the line: re-base at a support point on it. -/
theorem datum_rebase (f : Z3 → Z3) (d x y0 : Z3) (h0 : cross (y0 - x) d = 0) :
    datum f d x = datum f d y0 := by
  unfold datum
  apply Finset.sum_congr rfl
  intro y _
  rw [cross_sub_add y x y0 d, h0, add_zero]

theorem datum_eq_on_support : ∀ d ∈ dirs, ∀ y0 ∈ supp, datum mIn d y0 = datum mOut d y0 := by
  decide

/-- **Identical data.** Every lattice line in each of the nine directions has the same datum for the two
fields. -/
theorem same_data (d : Z3) (hd : d ∈ dirs) (x : Z3) : datum mIn d x = datum mOut d x := by
  by_cases h : ∃ y0 ∈ supp, cross (y0 - x) d = 0
  · obtain ⟨y0, hy0, h0⟩ := h
    rw [datum_rebase mIn d x y0 h0, datum_rebase mOut d x y0 h0]
    exact datum_eq_on_support d hd y0 hy0
  · push_neg at h
    unfold datum
    rw [Finset.sum_eq_zero (fun y hy => if_neg (h y hy)), Finset.sum_eq_zero (fun y hy => if_neg (h y hy))]

/-- Equal lengths (length 5 at each of the six voxels), different vectors at every voxel. -/
theorem equal_lengths : ∀ y ∈ supp, dot (mIn y) (mIn y) = 25 ∧ dot (mOut y) (mOut y) = 25 := by decide

theorem different : ∀ y ∈ supp, mIn y ≠ mOut y := by decide

/-- The common data are not all zero. -/
theorem data_nonzero : datum mIn (0, 1, 0) (1, 0, 0) = 4 := by decide

/-- The difference is six times the central-difference gradient of the unit point mass at the origin:
`mIn - mOut = 6 • (δ(y+e₁) - δ(y-e₁), δ(y+e₂) - δ(y-e₂), δ(y+e₃) - δ(y-e₃))`. -/
def delta0 (y : Z3) : ℤ := if y = 0 then 1 else 0

def cgrad (φ : Z3 → ℤ) (y : Z3) : Z3 :=
  (φ (y + (1, 0, 0)) - φ (y - (1, 0, 0)), φ (y + (0, 1, 0)) - φ (y - (0, 1, 0)),
    φ (y + (0, 0, 1)) - φ (y - (0, 0, 1)))

theorem difference_is_gradient (y : Z3) : mIn y - mOut y = (6 : ℤ) • cgrad delta0 y := by
  by_cases hy : y ∈ supp
  · revert y; decide
  · rw [mIn_eq_zero y hy, mOut_eq_zero y hy, sub_zero]
    obtain ⟨a, b, c⟩ := y
    simp only [supp, Finset.mem_insert, Finset.mem_singleton, not_or, Prod.mk.injEq] at hy
    simp only [cgrad, delta0, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk_eq_zero, Prod.smul_mk,
      smul_eq_mul]
    simp only [Prod.zero_eq_mk, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega

/-- A body diagonal distinguishes them: the nine-direction ambiguity is a property of this direction set. -/
theorem diagonal_distinguishes : datum mIn (1, 1, 1) (-1, 0, 0) ≠ datum mOut (1, 1, 1) (-1, 0, 0) := by
  decide

end MagTomo.Lattice


namespace MagTomo.Dichroic

open Matrix

/-! ## Linear-dichroic (XL-DOT) tomography, per spatial frequency

After the Fourier slice theorem, a projection along the unit ray `d` with linear polarisation `e ⊥ d` measures,
at every spatial frequency `ξ ⊥ d`, the number `e ⬝ (Ŝ ξ) e`, where `S = f₀ I + f_lin o oᵀ` is the symmetric
tensor field (Apseros et al., New J. Phys. 2025, Eq. 2). In a tilt series with rotation axis `a` (sample
frame) the rays are the unit vectors `d ⊥ a`; at frequency `ξ` only the rays with `d ⊥ ξ` contribute. -/

/-- Symmetrised tensor product `d₁ d₂ᵀ + d₂ d₁ᵀ`. -/
def symProd (d₁ d₂ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := vecMulVec d₁ d₂ + vecMulVec d₂ d₁

theorem quad_symProd (d₁ d₂ e : Fin 3 → ℝ) :
    e ⬝ᵥ (symProd d₁ d₂ *ᵥ e) = 2 * (e ⬝ᵥ d₁) * (e ⬝ᵥ d₂) := by
  simp only [symProd, mulVec, dotProduct, Fin.sum_univ_three, Matrix.add_apply, vecMulVec_apply]
  ring

theorem symProd_isSymm (d₁ d₂ : Fin 3 → ℝ) : (symProd d₁ d₂).IsSymm := by
  ext i j
  simp [symProd, vecMulVec, mul_comm, add_comm]

theorem symProd_ne_zero (d₁ d₂ : Fin 3 → ℝ) (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0) : symProd d₁ d₂ ≠ 0 := by
  intro h
  have key : d₁ ⬝ᵥ (symProd d₁ d₂ *ᵥ d₂) = (d₁ ⬝ᵥ d₁) * (d₂ ⬝ᵥ d₂) + (d₁ ⬝ᵥ d₂) ^ 2 := by
    simp only [symProd, mulVec, dotProduct, Fin.sum_univ_three, Matrix.add_apply, vecMulVec_apply]
    ring
  rw [h, zero_mulVec, dotProduct_zero] at key
  have p₁ : 0 < d₁ ⬝ᵥ d₁ := by
    have := dotProduct_self_star_pos_iff (v := d₁) |>.mpr h₁
    simpa using this
  have p₂ : 0 < d₂ ⬝ᵥ d₂ := by
    have := dotProduct_self_star_pos_iff (v := d₂) |>.mpr h₂
    simpa using this
  nlinarith [sq_nonneg (d₁ ⬝ᵥ d₂), mul_pos p₁ p₂]

theorem cross_cross_eq (u v w : Fin 3 → ℝ) : (u ⨯₃ v) ⨯₃ w = (u ⬝ᵥ w) • v - (v ⬝ᵥ w) • u := by
  ext i
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- A ray of the tilt series with axis `a` that contributes at frequency `ξ` is parallel to `a × ξ`. -/
theorem ray_parallel (a ξ d : Fin 3 → ℝ) (ha : d ⬝ᵥ a = 0) (hξ : d ⬝ᵥ ξ = 0) :
    (a ⨯₃ ξ) ⨯₃ d = 0 := by
  rw [cross_cross_eq, dotProduct_comm a d, dotProduct_comm ξ d, ha, hξ, zero_smul, zero_smul, sub_zero]

/-- If `c` is parallel to a nonzero `d`, everything perpendicular to `d` is perpendicular to `c`. -/
theorem perp_of_parallel (c d e : Fin 3 → ℝ) (hcd : c ⨯₃ d = 0) (hd : d ≠ 0) (he : e ⬝ᵥ d = 0) :
    e ⬝ᵥ c = 0 := by
  have id : (d ⬝ᵥ d) * (e ⬝ᵥ c) - (c ⬝ᵥ d) * (e ⬝ᵥ d) = e ⬝ᵥ (d ⨯₃ (c ⨯₃ d)) := by
    simp only [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hcd, map_zero, dotProduct_zero, he, mul_zero, sub_zero] at id
  have p : 0 < d ⬝ᵥ d := by simpa using (dotProduct_self_star_pos_iff (v := d)).mpr hd
  exact (mul_eq_zero.mp id).resolve_left p.ne'

/-- **Two tilt series leave a kernel at every frequency, whatever the polarisations.** For tilt axes `a₁, a₂`
and frequency `ξ`, the symmetric tensor `K = sym((a₁ × ξ)(a₂ × ξ)ᵀ)` is annihilated by every polarisation `e`
of every ray `d` (nonzero) of either tilt series that contributes at `ξ` (`d ⊥ ξ`). -/
theorem two_tilt_kernel (a₁ a₂ ξ d e : Fin 3 → ℝ) (hd0 : d ≠ 0)
    (hd : (d ⬝ᵥ a₁ = 0 ∨ d ⬝ᵥ a₂ = 0)) (hξ : d ⬝ᵥ ξ = 0) (he : e ⬝ᵥ d = 0) :
    e ⬝ᵥ (symProd (a₁ ⨯₃ ξ) (a₂ ⨯₃ ξ) *ᵥ e) = 0 := by
  rw [quad_symProd]
  rcases hd with h | h
  · rw [perp_of_parallel _ d e (ray_parallel a₁ ξ d h hξ) hd0 he]; ring
  · rw [perp_of_parallel _ d e (ray_parallel a₂ ξ d h hξ) hd0 he]; ring

/-- The two-tilt kernel element is a genuine (nonzero, symmetric) tensor when `ξ` is parallel to neither
axis. -/
theorem two_tilt_kernel_ne_zero (a₁ a₂ ξ : Fin 3 → ℝ) (h₁ : a₁ ⨯₃ ξ ≠ 0) (h₂ : a₂ ⨯₃ ξ ≠ 0) :
    symProd (a₁ ⨯₃ ξ) (a₂ ⨯₃ ξ) ≠ 0 ∧ (symProd (a₁ ⨯₃ ξ) (a₂ ⨯₃ ξ)).IsSymm :=
  ⟨symProd_ne_zero _ _ h₁ h₂, symProd_isSymm _ _⟩

/-! ### Three tilt series with horizontal and vertical polarisation

Geometry of XL-DOT (tilt about the beam axis, then rotation about the vertical axis): in the sample frame the
rotation axis of tilt series `k` is `aₖ = (tₖ, 1, 0)` up to scale (`tₖ = tan` of the tilt angle), the vertical
polarisation is `aₖ` itself and, at frequency `ξ`, the horizontal polarisation of the contributing ray is
parallel to `hₖ = |aₖ|² ξ - (aₖ ⬝ ξ) aₖ`. -/

def axis (t : ℝ) : Fin 3 → ℝ := ![t, 1, 0]

def hpol (t : ℝ) (ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(t ^ 2 + 1) * ξ 0 - (t * ξ 0 + ξ 1) * t, (t ^ 2 + 1) * ξ 1 - (t * ξ 0 + ξ 1), (t ^ 2 + 1) * ξ 2]

theorem hpol_eq (t : ℝ) (ξ : Fin 3 → ℝ) :
    hpol t ξ = (axis t ⬝ᵥ axis t) • ξ - (axis t ⬝ᵥ ξ) • axis t := by
  ext i
  fin_cases i <;>
  simp only [hpol, axis, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-- The horizontal polarisation `hₖ` and the vertical one `aₖ` are both perpendicular to the contributing ray
`aₖ × ξ`, and to each other. -/
theorem hpol_perp (t : ℝ) (ξ : Fin 3 → ℝ) :
    hpol t ξ ⬝ᵥ (axis t ⨯₃ ξ) = 0 ∧ axis t ⬝ᵥ (axis t ⨯₃ ξ) = 0 ∧ hpol t ξ ⬝ᵥ axis t = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp [hpol, axis, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

theorem det_hpol (t₁ t₂ t₃ : ℝ) (ξ : Fin 3 → ℝ) :
    (Matrix.of ![hpol t₁ ξ, hpol t₂ ξ, hpol t₃ ξ]).det
      = ξ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) * (t₁ - t₂) * (t₁ - t₃) * (t₂ - t₃) := by
  simp [Matrix.det_fin_three, hpol]
  ring

/-- **Three tilt series, H and V polarisation, injective.** If the three tilt axes are distinct, `ξ` is not in
the sample plane (`ξ₂ ≠ 0`) and not along the sample normal, then a symmetric tensor whose quadratic form
vanishes on the six polarisation vectors `aₖ, hₖ` is zero. -/
theorem three_tilt_HV_injective (t₁ t₂ t₃ : ℝ) (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃)
    (ξ : Fin 3 → ℝ) (hz : ξ 2 ≠ 0) (hxy : ξ 0 ^ 2 + ξ 1 ^ 2 ≠ 0)
    (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.IsSymm)
    (hV : ∀ t ∈ ({t₁, t₂, t₃} : Set ℝ), axis t ⬝ᵥ (S *ᵥ axis t) = 0)
    (hH : ∀ t ∈ ({t₁, t₂, t₃} : Set ℝ), hpol t ξ ⬝ᵥ (S *ᵥ hpol t ξ) = 0) : S = 0 := by
  have s10 : S 1 0 = S 0 1 := by simpa using congrFun (congrFun hS 0) 1
  have s20 : S 2 0 = S 0 2 := by simpa using congrFun (congrFun hS 0) 2
  have s21 : S 2 1 = S 1 2 := by simpa using congrFun (congrFun hS 1) 2
  -- the vertical channels: a quadratic in t with three distinct roots
  have qV : ∀ t ∈ ({t₁, t₂, t₃} : Set ℝ), S 0 0 * t ^ 2 + 2 * S 0 1 * t + S 1 1 = 0 := by
    intro t ht
    have := hV t ht
    simp only [axis, mulVec, dotProduct, Fin.sum_univ_three] at this
    simp at this
    rw [s10] at this
    linear_combination this
  have e1 := qV t₁ (by simp); have e2 := qV t₂ (by simp); have e3 := qV t₃ (by simp)
  have f12 : S 0 0 * (t₁ + t₂) + 2 * S 0 1 = 0 := by
    have : (t₁ - t₂) * (S 0 0 * (t₁ + t₂) + 2 * S 0 1) = 0 := by linear_combination e1 - e2
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h12)
  have f13 : S 0 0 * (t₁ + t₃) + 2 * S 0 1 = 0 := by
    have : (t₁ - t₃) * (S 0 0 * (t₁ + t₃) + 2 * S 0 1) = 0 := by linear_combination e1 - e3
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h13)
  have a00 : S 0 0 = 0 := by
    have : (t₂ - t₃) * S 0 0 = 0 := by linear_combination f12 - f13
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h23)
  have a01 : S 0 1 = 0 := by rw [a00] at f12; linarith
  have a11 : S 1 1 = 0 := by rw [a00, a01] at e1; linarith
  -- the horizontal channels: the form is now e₂ (w ⬝ e) with w = (2 S₀₂, 2 S₁₂, S₂₂)
  set w : Fin 3 → ℝ := ![2 * S 0 2, 2 * S 1 2, S 2 2] with hw
  have qH : ∀ t ∈ ({t₁, t₂, t₃} : Set ℝ), hpol t ξ ⬝ᵥ w = 0 := by
    intro t ht
    have h := hH t ht
    have hz' : hpol t ξ 2 ≠ 0 := by
      simp only [hpol, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      exact mul_ne_zero (by positivity) hz
    have : hpol t ξ 2 * (hpol t ξ ⬝ᵥ w) = 0 := by
      rw [← h]
      simp only [mulVec, dotProduct, Fin.sum_univ_three, hw]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      rw [s10, s20, s21, a00, a01, a11]
      ring
    exact (mul_eq_zero.mp this).resolve_left hz'
  have hdet : (Matrix.of ![hpol t₁ ξ, hpol t₂ ξ, hpol t₃ ξ]).det ≠ 0 := by
    rw [det_hpol]
    have := sub_ne_zero.mpr h12; have := sub_ne_zero.mpr h13; have := sub_ne_zero.mpr h23
    positivity
  have hw0 : w = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero hdet
    ext i
    fin_cases i
    · simpa [mulVec] using qH t₁ (by simp)
    · simpa [mulVec] using qH t₂ (by simp)
    · simpa [mulVec] using qH t₃ (by simp)
  have a02 : S 0 2 = 0 := by have := congrFun hw0 0; simp [hw] at this; linarith
  have a12 : S 1 2 = 0 := by have := congrFun hw0 1; simp [hw] at this; linarith
  have a22 : S 2 2 = 0 := by have := congrFun hw0 2; simpa [hw] using this
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a00, a01, a02, a11, a12, a22, s10, s20, s21]

end MagTomo.Dichroic

#print axioms MagTomo.xmcd_hedgehog
#print axioms MagTomo.xmcd_antihedgehog
#print axioms MagTomo.chord_integral_zero
#print axioms MagTomo.integral_radial_line
#print axioms MagTomo.xmcd_gradient_zero
#print axioms MagTomo.xmcd_shell
#print axioms MagTomo.integrable_hedgehog_line
#print axioms MagTomo.norm_shell
#print axioms MagTomo.hedgehog_ne_anti
#print axioms MagTomo.Lattice.same_data
#print axioms MagTomo.Lattice.equal_lengths
#print axioms MagTomo.Lattice.different
#print axioms MagTomo.Lattice.data_nonzero
#print axioms MagTomo.Lattice.difference_is_gradient
#print axioms MagTomo.Lattice.diagonal_distinguishes
#print axioms MagTomo.Lattice.onLine_iff
#print axioms MagTomo.Dichroic.two_tilt_kernel
#print axioms MagTomo.Dichroic.two_tilt_kernel_ne_zero
#print axioms MagTomo.Dichroic.three_tilt_HV_injective
#print axioms MagTomo.Dichroic.det_hpol
#print axioms MagTomo.Dichroic.hpol_eq
#print axioms MagTomo.Dichroic.hpol_perp
