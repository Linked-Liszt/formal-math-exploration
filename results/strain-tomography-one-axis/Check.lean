/-
Check file for results/strain-tomography-one-axis (run W4-E, 2026-11-29). Not part of the library.
Check from lean/ with:  ./capped.sh -m 8G lake env lean ../results/strain-tomography-one-axis/Check.lean

Per-frequency statements for strain tomography about one rotation axis a = e₃ (Fourier side; the Fourier slice
reduction from ray data to these symbols is on paper, PROOF.md §1).

* `shear_symbol_invisible` (any frequency k): with w = a × k and v = k × w, the stress symbol
  S = w vᵀ + v wᵀ is symmetric, trace-free, satisfies the equilibrium condition S k = 0, and its isotropic strain
  ε = α S + β tr(S) I has zero transverse data on w⊥ = span{k, v}; it is nonzero when k is not parallel to a.
* `one_axis_kernel_general` (any k with k₀² + k₁² ≠ 0, i.e. not parallel to a): if S is symmetric, S k = 0, and
  the two diagonal transverse data kᵀεk and vᵀεv vanish, with α ≠ 0 and β ≠ 0, then S is a multiple of
  w vᵀ + v wᵀ.  (The third datum kᵀεv vanishes automatically.)  `one_axis_kernel` is the same in the adapted
  frame k = (p, 0, q); `kernel_poly` is the polynomial certificate behind the general version.
* `second_axis_datum`, `orthogonal_axes_factor`: what a second axis adds on the kernel; `k₀k₁k₂|k|⁴` for e₃, e₁.
* `mixed_component_sees_shear`: the mixed (odd ring harmonic) datum on the kernel is α c |v|² |w|².
No sorry, no native_decide, no axioms beyond propext, Classical.choice, Quot.sound.
-/
import Mathlib

open Matrix

namespace StrainOneAxis

abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

/-- Isotropic compliance: the elastic strain of the stress `S` (α = (1+ν)/E, β = -ν/E). -/
def strainOf (α β : ℝ) (S : M3) : M3 := α • S + (β * S.trace) • (1 : M3)

/-- The datum `xᵀ E y`. -/
def bil (E : M3) (x y : Fin 3 → ℝ) : ℝ := x ⬝ᵥ (E *ᵥ y)

/-- The rotation axis. -/
def ax : Fin 3 → ℝ := ![0, 0, 1]

/-- **The one-axis shear symbol is invisible.** For every frequency `k`, with `w = a × k` (the unique beam
direction of the rotation that is perpendicular to `k`) and `v = k × w`, the symbol `S = w vᵀ + v wᵀ` is
symmetric, trace-free, in equilibrium (`S k = 0`), and its strain has zero data on the transverse plane
`w⊥ = span{k, v}`; also `w ⊥ a`, `w ⊥ k`, `v ⊥ k`, `v ⊥ w`, and `wᵀ S v = |w|⁴ |k|²`, nonzero unless `k ∥ a`. -/
theorem shear_symbol_invisible (α β : ℝ) (k : Fin 3 → ℝ) :
    let w := crossProduct ax k
    let v := crossProduct k w
    let S : M3 := vecMulVec w v + vecMulVec v w
    Sᵀ = S ∧ S *ᵥ k = 0 ∧ S.trace = 0 ∧
      w ⬝ᵥ ax = 0 ∧ w ⬝ᵥ k = 0 ∧ v ⬝ᵥ k = 0 ∧ v ⬝ᵥ w = 0 ∧
      bil (strainOf α β S) k k = 0 ∧ bil (strainOf α β S) k v = 0 ∧ bil (strainOf α β S) v v = 0 ∧
      w ⬝ᵥ (S *ᵥ v) = (k 0 ^ 2 + k 1 ^ 2) ^ 2 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) := by
  intro w v S
  have hw : w = ![-k 1, k 0, 0] := by
    simp only [w, ax, cross_apply]; ext i; fin_cases i <;> simp
  have hv : v = ![-(k 0 * k 2), -(k 1 * k 2), k 0 ^ 2 + k 1 ^ 2] := by
    simp only [v, hw, cross_apply]; ext i; fin_cases i <;> simp <;> ring
  have hS : S = vecMulVec ![-k 1, k 0, 0] ![-(k 0 * k 2), -(k 1 * k 2), k 0 ^ 2 + k 1 ^ 2]
      + vecMulVec ![-(k 0 * k 2), -(k 1 * k 2), k 0 ^ 2 + k 1 ^ 2] ![-k 1, k 0, 0] := by
    simp only [S, hw, hv]
  have htr : S.trace = 0 := by
    rw [hS]; simp [trace, Fin.sum_univ_three, vecMulVec]; ring
  refine ⟨?_, ?_, htr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS]; ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec] <;> ring
  · rw [hS]; ext i; fin_cases i <;> simp [vecMulVec, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · rw [hw]; simp [ax, dotProduct, Fin.sum_univ_three]
  · rw [hw]; simp [dotProduct, Fin.sum_univ_three]; ring
  · rw [hv]; simp [dotProduct, Fin.sum_univ_three]; ring
  · rw [hv, hw]; simp [dotProduct, Fin.sum_univ_three]; ring
  · unfold bil strainOf; rw [htr, hS]
    simp [vecMulVec, mulVec, dotProduct, Fin.sum_univ_three]; ring
  · unfold bil strainOf; rw [htr, hS, hv]
    simp [vecMulVec, mulVec, dotProduct, Fin.sum_univ_three]; ring
  · unfold bil strainOf; rw [htr, hS, hv]
    simp [vecMulVec, mulVec, dotProduct, Fin.sum_univ_three]; ring
  · rw [hS, hv, hw]; simp [vecMulVec, mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- In the adapted frame `k = (p, 0, q)` the beam is `w = a × k = (0, p, 0)` and `v = k × w = (-pq, 0, p²)`. -/
theorem adapted_frame (p q : ℝ) :
    crossProduct ax ![p, 0, q] = ![0, p, 0] ∧ crossProduct ![p, 0, q] ![0, p, 0] = ![-(p * q), 0, p ^ 2] := by
  constructor <;> (ext i; fin_cases i <;> simp [ax, cross_apply] <;> ring)

/-- **The one-axis kernel under equilibrium is exactly the shear line.** Adapted frame `k = (p, 0, q)`, `p ≠ 0`
(`k` not parallel to the axis), isotropic compliance with `α ≠ 0`, `β ≠ 0`. If the symmetric stress symbol `S`
satisfies equilibrium `S k = 0` and the strain data `kᵀεk` and `vᵀεv` vanish, then `S = c (w vᵀ + v wᵀ)`. -/
theorem one_axis_kernel (α β p q : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) (hp : p ≠ 0)
    (s00 s01 s02 s11 s12 s22 : ℝ) :
    let S : M3 := !![s00, s01, s02; s01, s11, s12; s02, s12, s22]
    S *ᵥ ![p, 0, q] = 0 →
    bil (strainOf α β S) ![p, 0, q] ![p, 0, q] = 0 →
    bil (strainOf α β S) ![-(p * q), 0, p ^ 2] ![-(p * q), 0, p ^ 2] = 0 →
    ∃ c : ℝ, S = c • (vecMulVec ![0, p, 0] ![-(p * q), 0, p ^ 2]
      + vecMulVec ![-(p * q), 0, p ^ 2] ![0, p, 0]) := by
  intro S heq d1 d2
  have e0 : p * s00 + q * s02 = 0 := by
    have := congrFun heq 0; simp [S, mulVec, dotProduct, Fin.sum_univ_three] at this; linear_combination this
  have e1 : p * s01 + q * s12 = 0 := by
    have := congrFun heq 1; simp [S, mulVec, dotProduct, Fin.sum_univ_three] at this; linear_combination this
  have e2 : p * s02 + q * s22 = 0 := by
    have := congrFun heq 2; simp [S, mulVec, dotProduct, Fin.sum_univ_three] at this; linear_combination this
  have D1 : α * (p ^ 2 * s00 + 2 * p * q * s02 + q ^ 2 * s22) + β * (s00 + s11 + s22) * (p ^ 2 + q ^ 2) = 0 := by
    unfold bil strainOf at d1
    simp [S, mulVec, dotProduct, Fin.sum_univ_three, trace, Matrix.one_apply] at d1
    linear_combination d1
  have D2 : α * (p ^ 2 * q ^ 2 * s00 - 2 * p ^ 3 * q * s02 + p ^ 4 * s22)
      + β * (s00 + s11 + s22) * (p ^ 2 * q ^ 2 + p ^ 4) = 0 := by
    unfold bil strainOf at d2
    simp [S, mulVec, dotProduct, Fin.sum_univ_three, trace, Matrix.one_apply] at d2
    linear_combination d2
  have hK : p ^ 2 + q ^ 2 ≠ 0 := by positivity
  have hp2 : p ^ 2 ≠ 0 := by positivity
  -- the trace channel: kᵀ ε k = β tr(S) |k|²
  have ht : s00 + s11 + s22 = 0 := by
    have H : β * (p ^ 2 + q ^ 2) * (s00 + s11 + s22) = 0 := by
      linear_combination D1 - α * p * e0 - α * q * e2
    exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero hβ hK)
  -- vᵀ S v = 0
  have h5 : q ^ 2 * s00 - 2 * p * q * s02 + p ^ 2 * s22 = 0 := by
    have H : α * p ^ 2 * (q ^ 2 * s00 - 2 * p * q * s02 + p ^ 2 * s22) = 0 := by
      linear_combination D2 - β * (p ^ 2 * q ^ 2 + p ^ 4) * ht
    exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero hα hp2)
  have hs02 : s02 = 0 := by
    have H : (p ^ 2 + q ^ 2) ^ 2 * s02 = 0 := by
      linear_combination q ^ 3 * e0 + p ^ 3 * e2 - p * q * h5
    exact (mul_eq_zero.mp H).resolve_left (pow_ne_zero 2 hK)
  have hs00 : s00 = 0 := by
    have H : p * s00 = 0 := by linear_combination e0 - q * hs02
    exact (mul_eq_zero.mp H).resolve_left hp
  have hs22 : s22 = 0 := by
    have H : p ^ 2 * s22 = 0 := by linear_combination h5 - q ^ 2 * hs00 + 2 * p * q * hs02
    exact (mul_eq_zero.mp H).resolve_left hp2
  have hs11 : s11 = 0 := by linear_combination ht - hs00 - hs22
  have hs01 : s01 = -(q * s12) / p := by
    field_simp; linear_combination e1
  refine ⟨s12 / p ^ 3, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S, vecMulVec, hs00, hs02, hs11, hs22, hs01] <;> field_simp

/-- Certificate lemma (polynomial coordinates, generated from the resolution of identity
`r|k|² I = r kkᵀ + |k|² wwᵀ + vvᵀ`, `r = k₀²+k₁²`): if the symmetric `S` (entries `sᵢⱼ`) has `S k = 0`,
`tr S = 0` and `vᵀ S v = 0`, then `(r|k|²)² S = |k|² (wᵀSv) (w vᵀ + v wᵀ)` entrywise. -/
theorem kernel_poly (k0 k1 k2 s00 s01 s02 s11 s12 s22 : ℝ)
    (g0 : s00*k0 + s01*k1 + s02*k2 = 0) (g1 : s01*k0 + s11*k1 + s12*k2 = 0)
    (g2 : s02*k0 + s12*k1 + s22*k2 = 0) (ht : s00 + s11 + s22 = 0)
    (hv : (-(k0*k2))*s00*(-(k0*k2)) + (-(k0*k2))*s01*(-(k1*k2)) + (-(k0*k2))*s02*(k0^2+k1^2) + (-(k1*k2))*s01*(-(k0*k2)) + (-(k1*k2))*s11*(-(k1*k2)) + (-(k1*k2))*s12*(k0^2+k1^2) + (k0^2+k1^2)*s02*(-(k0*k2)) + (k0^2+k1^2)*s12*(-(k1*k2)) + (k0^2+k1^2)*s22*(k0^2+k1^2) = 0) :
    let wSv := (-k1)*s00*(-(k0*k2)) + (-k1)*s01*(-(k1*k2)) + (-k1)*s02*(k0^2+k1^2) + k0*s01*(-(k0*k2)) + k0*s11*(-(k1*k2)) + k0*s12*(k0^2+k1^2) + 0*s02*(-(k0*k2)) + 0*s12*(-(k1*k2)) + 0*s22*(k0^2+k1^2)
    ((k0^2+k1^2)*(k0^2+k1^2+k2^2))^2 * s00 = (k0^2+k1^2+k2^2) * wSv * ((-k1)*(-(k0*k2)) + (-(k0*k2))*(-k1)) ∧
    ((k0^2+k1^2)*(k0^2+k1^2+k2^2))^2 * s01 = (k0^2+k1^2+k2^2) * wSv * ((-k1)*(-(k1*k2)) + (-(k0*k2))*k0) ∧
    ((k0^2+k1^2)*(k0^2+k1^2+k2^2))^2 * s02 = (k0^2+k1^2+k2^2) * wSv * ((-k1)*(k0^2+k1^2) + (-(k0*k2))*0) ∧
    ((k0^2+k1^2)*(k0^2+k1^2+k2^2))^2 * s11 = (k0^2+k1^2+k2^2) * wSv * (k0*(-(k1*k2)) + (-(k1*k2))*k0) ∧
    ((k0^2+k1^2)*(k0^2+k1^2+k2^2))^2 * s12 = (k0^2+k1^2+k2^2) * wSv * (k0*(k0^2+k1^2) + (-(k1*k2))*0) ∧
    ((k0^2+k1^2)*(k0^2+k1^2+k2^2))^2 * s22 = (k0^2+k1^2+k2^2) * wSv * (0*(k0^2+k1^2) + (k0^2+k1^2)*0) := by
  intro wSv
  have cs00 : ((k0^2+k1^2)*(k0^2+k1^2+k2^2))^2 * s00 = (k0^2+k1^2+k2^2) * wSv * ((-k1)*(-(k0*k2)) + (-(k0*k2))*(-k1)) := by
    simp only [wSv]; linear_combination ((k0^2+k1^2)*k0*((k0^2+k1^2)*k0*k0 + (k0^2+k1^2+k2^2)*(-k1)*(-k1) + (-(k0*k2))*(-(k0*k2))) + (k0^2+k1^2)*((k0^2+k1^2+k2^2)*(-k1)*(-k1) + (-(k0*k2))*(-(k0*k2)))*k0 - (k0^2+k1^2+k2^2)*(k0^2+k1^2)*k0*(-k1)*(-k1)) * g0 + ((k0^2+k1^2)*k0*((k0^2+k1^2)*k1*k0 + (k0^2+k1^2+k2^2)*k0*(-k1) + (-(k1*k2))*(-(k0*k2))) + (k0^2+k1^2)*((k0^2+k1^2+k2^2)*(-k1)*k0 + (-(k0*k2))*(-(k1*k2)))*k0 - (k0^2+k1^2+k2^2)*(k0^2+k1^2)*k1*(-k1)*(-k1)) * g1 + ((k0^2+k1^2)*k0*((k0^2+k1^2)*k2*k0 + (k0^2+k1^2+k2^2)*0*(-k1) + (k0^2+k1^2)*(-(k0*k2))) + (k0^2+k1^2)*((k0^2+k1^2+k2^2)*(-k1)*0 + (-(k0*k2))*(k0^2+k1^2))*k0 - (k0^2+k1^2+k2^2)*(k0^2+k1^2)*k2*(-k1)*(-k1)) * g2 + ((k0^2+k1^2)*(k0^2+k1^2+k2^2)^2*(-k1)*(-k1)) * ht + (-(k0^2+k1^2+k2^2)*(-k1)*(-k1) + (-(k0*k2))*(-(k0*k2))) * hv
  have cs01 : ((k0^2+k1^2)*(k0^2+k1^2+k2^2))^2 * s01 = (k0^2+k1^2+k2^2) * wSv * ((-k1)*(-(k1*k2)) + (-(k0*k2))*k0) := by
    simp only [wSv]; linear_combination ((k0^2+k1^2)*k0*((k0^2+k1^2)*k0*k1 + (k0^2+k1^2+k2^2)*(-k1)*k0 + (-(k0*k2))*(-(k1*k2))) + (k0^2+k1^2)*((k0^2+k1^2+k2^2)*(-k1)*(-k1) + (-(k0*k2))*(-(k0*k2)))*k1 - (k0^2+k1^2+k2^2)*(k0^2+k1^2)*k0*(-k1)*k0) * g0 + ((k0^2+k1^2)*k0*((k0^2+k1^2)*k1*k1 + (k0^2+k1^2+k2^2)*k0*k0 + (-(k1*k2))*(-(k1*k2))) + (k0^2+k1^2)*((k0^2+k1^2+k2^2)*(-k1)*k0 + (-(k0*k2))*(-(k1*k2)))*k1 - (k0^2+k1^2+k2^2)*(k0^2+k1^2)*k1*(-k1)*k0) * g1 + ((k0^2+k1^2)*k0*((k0^2+k1^2)*k2*k1 + (k0^2+k1^2+k2^2)*0*k0 + (k0^2+k1^2)*(-(k1*k2))) + (k0^2+k1^2)*((k0^2+k1^2+k2^2)*(-k1)*0 + (-(k0*k2))*(k0^2+k1^2))*k1 - (k0^2+k1^2+k2^2)*(k0^2+k1^2)*k2*(-k1)*k0) * g2 + ((k0^2+k1^2)*(k0^2+k1^2+k2^2)^2*(-k1)*k0) * ht + (-(k0^2+k1^2+k2^2)*(-k1)*k0 + (-(k0*k2))*(-(k1*k2))) * hv
  have cs02 : ((k0^2+k1^2)*(k0^2+k1^2+k2^2))^2 * s02 = (k0^2+k1^2+k2^2) * wSv * ((-k1)*(k0^2+k1^2) + (-(k0*k2))*0) := by
    simp only [wSv]; linear_combination ((k0^2+k1^2)*k0*((k0^2+k1^2)*k0*k2 + (k0^2+k1^2+k2^2)*(-k1)*0 + (-(k0*k2))*(k0^2+k1^2)) + (k0^2+k1^2)*((k0^2+k1^2+k2^2)*(-k1)*(-k1) + (-(k0*k2))*(-(k0*k2)))*k2 - (k0^2+k1^2+k2^2)*(k0^2+k1^2)*k0*(-k1)*0) * g0 + ((k0^2+k1^2)*k0*((k0^2+k1^2)*k1*k2 + (k0^2+k1^2+k2^2)*k0*0 + (-(k1*k2))*(k0^2+k1^2)) + (k0^2+k1^2)*((k0^2+k1^2+k2^2)*(-k1)*k0 + (-(k0*k2))*(-(k1*k2)))*k2 - (k0^2+k1^2+k2^2)*(k0^2+k1^2)*k1*(-k1)*0) * g1 + ((k0^2+k1^2)*k0*((k0^2+k1^2)*k2*k2 + (k0^2+k1^2+k2^2)*0*0 + (k0^2+k1^2)*(k0^2+k1^2)) + (k0^2+k1^2)*((k0^2+k1^2+k2^2)*(-k1)*0 + (-(k0*k2))*(k0^2+k1^2))*k2 - (k0^2+k1^2+k2^2)*(k0^2+k1^2)*k2*(-k1)*0) * g2 + ((k0^2+k1^2)*(k0^2+k1^2+k2^2)^2*(-k1)*0) * ht + (-(k0^2+k1^2+k2^2)*(-k1)*0 + (-(k0*k2))*(k0^2+k1^2)) * hv
  have cs11 : ((k0^2+k1^2)*(k0^2+k1^2+k2^2))^2 * s11 = (k0^2+k1^2+k2^2) * wSv * (k0*(-(k1*k2)) + (-(k1*k2))*k0) := by
    simp only [wSv]; linear_combination ((k0^2+k1^2)*k1*((k0^2+k1^2)*k0*k1 + (k0^2+k1^2+k2^2)*(-k1)*k0 + (-(k0*k2))*(-(k1*k2))) + (k0^2+k1^2)*((k0^2+k1^2+k2^2)*k0*(-k1) + (-(k1*k2))*(-(k0*k2)))*k1 - (k0^2+k1^2+k2^2)*(k0^2+k1^2)*k0*k0*k0) * g0 + ((k0^2+k1^2)*k1*((k0^2+k1^2)*k1*k1 + (k0^2+k1^2+k2^2)*k0*k0 + (-(k1*k2))*(-(k1*k2))) + (k0^2+k1^2)*((k0^2+k1^2+k2^2)*k0*k0 + (-(k1*k2))*(-(k1*k2)))*k1 - (k0^2+k1^2+k2^2)*(k0^2+k1^2)*k1*k0*k0) * g1 + ((k0^2+k1^2)*k1*((k0^2+k1^2)*k2*k1 + (k0^2+k1^2+k2^2)*0*k0 + (k0^2+k1^2)*(-(k1*k2))) + (k0^2+k1^2)*((k0^2+k1^2+k2^2)*k0*0 + (-(k1*k2))*(k0^2+k1^2))*k1 - (k0^2+k1^2+k2^2)*(k0^2+k1^2)*k2*k0*k0) * g2 + ((k0^2+k1^2)*(k0^2+k1^2+k2^2)^2*k0*k0) * ht + (-(k0^2+k1^2+k2^2)*k0*k0 + (-(k1*k2))*(-(k1*k2))) * hv
  have cs12 : ((k0^2+k1^2)*(k0^2+k1^2+k2^2))^2 * s12 = (k0^2+k1^2+k2^2) * wSv * (k0*(k0^2+k1^2) + (-(k1*k2))*0) := by
    simp only [wSv]; linear_combination ((k0^2+k1^2)*k1*((k0^2+k1^2)*k0*k2 + (k0^2+k1^2+k2^2)*(-k1)*0 + (-(k0*k2))*(k0^2+k1^2)) + (k0^2+k1^2)*((k0^2+k1^2+k2^2)*k0*(-k1) + (-(k1*k2))*(-(k0*k2)))*k2 - (k0^2+k1^2+k2^2)*(k0^2+k1^2)*k0*k0*0) * g0 + ((k0^2+k1^2)*k1*((k0^2+k1^2)*k1*k2 + (k0^2+k1^2+k2^2)*k0*0 + (-(k1*k2))*(k0^2+k1^2)) + (k0^2+k1^2)*((k0^2+k1^2+k2^2)*k0*k0 + (-(k1*k2))*(-(k1*k2)))*k2 - (k0^2+k1^2+k2^2)*(k0^2+k1^2)*k1*k0*0) * g1 + ((k0^2+k1^2)*k1*((k0^2+k1^2)*k2*k2 + (k0^2+k1^2+k2^2)*0*0 + (k0^2+k1^2)*(k0^2+k1^2)) + (k0^2+k1^2)*((k0^2+k1^2+k2^2)*k0*0 + (-(k1*k2))*(k0^2+k1^2))*k2 - (k0^2+k1^2+k2^2)*(k0^2+k1^2)*k2*k0*0) * g2 + ((k0^2+k1^2)*(k0^2+k1^2+k2^2)^2*k0*0) * ht + (-(k0^2+k1^2+k2^2)*k0*0 + (-(k1*k2))*(k0^2+k1^2)) * hv
  have cs22 : ((k0^2+k1^2)*(k0^2+k1^2+k2^2))^2 * s22 = (k0^2+k1^2+k2^2) * wSv * (0*(k0^2+k1^2) + (k0^2+k1^2)*0) := by
    simp only [wSv]; linear_combination ((k0^2+k1^2)*k2*((k0^2+k1^2)*k0*k2 + (k0^2+k1^2+k2^2)*(-k1)*0 + (-(k0*k2))*(k0^2+k1^2)) + (k0^2+k1^2)*((k0^2+k1^2+k2^2)*0*(-k1) + (k0^2+k1^2)*(-(k0*k2)))*k2 - (k0^2+k1^2+k2^2)*(k0^2+k1^2)*k0*0*0) * g0 + ((k0^2+k1^2)*k2*((k0^2+k1^2)*k1*k2 + (k0^2+k1^2+k2^2)*k0*0 + (-(k1*k2))*(k0^2+k1^2)) + (k0^2+k1^2)*((k0^2+k1^2+k2^2)*0*k0 + (k0^2+k1^2)*(-(k1*k2)))*k2 - (k0^2+k1^2+k2^2)*(k0^2+k1^2)*k1*0*0) * g1 + ((k0^2+k1^2)*k2*((k0^2+k1^2)*k2*k2 + (k0^2+k1^2+k2^2)*0*0 + (k0^2+k1^2)*(k0^2+k1^2)) + (k0^2+k1^2)*((k0^2+k1^2+k2^2)*0*0 + (k0^2+k1^2)*(k0^2+k1^2))*k2 - (k0^2+k1^2+k2^2)*(k0^2+k1^2)*k2*0*0) * g2 + ((k0^2+k1^2)*(k0^2+k1^2+k2^2)^2*0*0) * ht + (-(k0^2+k1^2+k2^2)*0*0 + (k0^2+k1^2)*(k0^2+k1^2)) * hv
  exact ⟨cs00, cs01, cs02, cs11, cs12, cs22⟩

/-- **The one-axis kernel under equilibrium, any frequency off the axis (frame-free).** For `k` not parallel
to `a = e₃` (`k₀² + k₁² ≠ 0`), `α ≠ 0`, `β ≠ 0`: if the symmetric stress symbol `S` satisfies `S k = 0` and
the strain data `kᵀεk`, `vᵀεv` vanish (`w = a × k`, `v = k × w`), then `S = c (w vᵀ + v wᵀ)`. -/
theorem one_axis_kernel_general (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) (k : Fin 3 → ℝ)
    (hk : k 0 ^ 2 + k 1 ^ 2 ≠ 0) (S : M3) (hS : Sᵀ = S) :
    let w := crossProduct ax k
    let v := crossProduct k w
    S *ᵥ k = 0 → bil (strainOf α β S) k k = 0 → bil (strainOf α β S) v v = 0 →
    ∃ c : ℝ, S = c • (vecMulVec w v + vecMulVec v w) := by
  intro w v heq d1 d2
  obtain ⟨k0, k1, k2, rfl⟩ : ∃ a b c : ℝ, k = ![a, b, c] :=
    ⟨k 0, k 1, k 2, by ext i; fin_cases i <;> rfl⟩
  have hw : w = ![-k1, k0, 0] := by
    simp only [w, ax, cross_apply]; ext i; fin_cases i <;> simp
  have hv : v = ![-(k0 * k2), -(k1 * k2), k0 ^ 2 + k1 ^ 2] := by
    simp only [v, hw, cross_apply]; ext i; fin_cases i <;> simp <;> ring
  rw [hv] at d2
  rw [hw, hv]
  simp at hk
  have h10 : S 1 0 = S 0 1 := by have := congrFun (congrFun hS 0) 1; simpa [Matrix.transpose_apply] using this
  have h20 : S 2 0 = S 0 2 := by have := congrFun (congrFun hS 0) 2; simpa [Matrix.transpose_apply] using this
  have h21 : S 2 1 = S 1 2 := by have := congrFun (congrFun hS 1) 2; simpa [Matrix.transpose_apply] using this
  have hSe : S = !![S 0 0, S 0 1, S 0 2; S 0 1, S 1 1, S 1 2; S 0 2, S 1 2, S 2 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h20, h21]
  generalize S 0 0 = s00 at hSe
  generalize S 0 1 = s01 at hSe
  generalize S 0 2 = s02 at hSe
  generalize S 1 1 = s11 at hSe
  generalize S 1 2 = s12 at hSe
  generalize S 2 2 = s22 at hSe
  subst hSe
  have g0 : s00*k0 + s01*k1 + s02*k2 = 0 := by
    have := congrFun heq 0; simp [mulVec, dotProduct, Fin.sum_univ_three] at this; linear_combination this
  have g1 : s01*k0 + s11*k1 + s12*k2 = 0 := by
    have := congrFun heq 1; simp [mulVec, dotProduct, Fin.sum_univ_three] at this; linear_combination this
  have g2 : s02*k0 + s12*k1 + s22*k2 = 0 := by
    have := congrFun heq 2; simp [mulVec, dotProduct, Fin.sum_univ_three] at this; linear_combination this
  unfold bil strainOf at d1 d2
  simp [mulVec, dotProduct, Fin.sum_univ_three, trace, Matrix.one_apply] at d1 d2
  have hK : k0 ^ 2 + k1 ^ 2 + k2 ^ 2 ≠ 0 := by
    intro h0; apply hk; nlinarith [sq_nonneg k0, sq_nonneg k1, sq_nonneg k2]
  have ht : s00 + s11 + s22 = 0 := by
    have H : β * (k0 ^ 2 + k1 ^ 2 + k2 ^ 2) * (s00 + s11 + s22) = 0 := by
      linear_combination d1 - α * k0 * g0 - α * k1 * g1 - α * k2 * g2
    exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero hβ hK)
  have hvv : (-(k0*k2))*s00*(-(k0*k2)) + (-(k0*k2))*s01*(-(k1*k2)) + (-(k0*k2))*s02*(k0^2+k1^2) + (-(k1*k2))*s01*(-(k0*k2)) + (-(k1*k2))*s11*(-(k1*k2)) + (-(k1*k2))*s12*(k0^2+k1^2) + (k0^2+k1^2)*s02*(-(k0*k2)) + (k0^2+k1^2)*s12*(-(k1*k2)) + (k0^2+k1^2)*s22*(k0^2+k1^2) = 0 := by
    have H : α * ((-(k0*k2))*s00*(-(k0*k2)) + (-(k0*k2))*s01*(-(k1*k2)) + (-(k0*k2))*s02*(k0^2+k1^2) + (-(k1*k2))*s01*(-(k0*k2)) + (-(k1*k2))*s11*(-(k1*k2)) + (-(k1*k2))*s12*(k0^2+k1^2) + (k0^2+k1^2)*s02*(-(k0*k2)) + (k0^2+k1^2)*s12*(-(k1*k2)) + (k0^2+k1^2)*s22*(k0^2+k1^2)) = 0 := by
      linear_combination d2 - β * ((k0 * k2) ^ 2 + (k1 * k2) ^ 2 + (k0 ^ 2 + k1 ^ 2) ^ 2) * ht
    exact (mul_eq_zero.mp H).resolve_left hα
  obtain ⟨c00, c01, c02, c11, c12, c22⟩ := kernel_poly k0 k1 k2 s00 s01 s02 s11 s12 s22 g0 g1 g2 ht hvv
  set W := (-k1)*s00*(-(k0*k2)) + (-k1)*s01*(-(k1*k2)) + (-k1)*s02*(k0^2+k1^2) + k0*s01*(-(k0*k2)) + k0*s11*(-(k1*k2)) + k0*s12*(k0^2+k1^2) + 0*s02*(-(k0*k2)) + 0*s12*(-(k1*k2)) + 0*s22*(k0^2+k1^2) with hW
  have hD : ((k0^2+k1^2)*(k0^2+k1^2+k2^2))^2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hk hK)
  have e00 : s00 = (k0^2+k1^2+k2^2) * W * ((-k1)*(-(k0*k2)) + (-(k0*k2))*(-k1)) / ((k0^2+k1^2)*(k0^2+k1^2+k2^2))^2 := by
    rw [eq_div_iff hD]; linear_combination c00
  have e01 : s01 = (k0^2+k1^2+k2^2) * W * ((-k1)*(-(k1*k2)) + (-(k0*k2))*k0) / ((k0^2+k1^2)*(k0^2+k1^2+k2^2))^2 := by
    rw [eq_div_iff hD]; linear_combination c01
  have e02 : s02 = (k0^2+k1^2+k2^2) * W * ((-k1)*(k0^2+k1^2) + (-(k0*k2))*0) / ((k0^2+k1^2)*(k0^2+k1^2+k2^2))^2 := by
    rw [eq_div_iff hD]; linear_combination c02
  have e11 : s11 = (k0^2+k1^2+k2^2) * W * (k0*(-(k1*k2)) + (-(k1*k2))*k0) / ((k0^2+k1^2)*(k0^2+k1^2+k2^2))^2 := by
    rw [eq_div_iff hD]; linear_combination c11
  have e12 : s12 = (k0^2+k1^2+k2^2) * W * (k0*(k0^2+k1^2) + (-(k1*k2))*0) / ((k0^2+k1^2)*(k0^2+k1^2+k2^2))^2 := by
    rw [eq_div_iff hD]; linear_combination c12
  have e22 : s22 = (k0^2+k1^2+k2^2) * W * (0*(k0^2+k1^2) + (k0^2+k1^2)*0) / ((k0^2+k1^2)*(k0^2+k1^2+k2^2))^2 := by
    rw [eq_div_iff hD]; linear_combination c22
  refine ⟨W / ((k0^2+k1^2)^2 * (k0^2+k1^2+k2^2)), ?_⟩
  rw [e00, e01, e02, e11, e12, e22]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vecMulVec] <;> field_simp <;> ring

/-- **What a second axis adds.** Second rotation axis `b` (any vector): its beam at frequency `k` is
`w_b = b × k`, with transverse vector `v_b = k × w_b`. On the one-axis kernel `S = c (w vᵀ + v wᵀ)` the
second-axis data `kᵀεk` and `kᵀεv_b` vanish and the only remaining datum is
`v_bᵀ ε v_b = 2 α c (w·v_b)(v·v_b)`. With `one_axis_kernel`: two axes determine `S(k)` iff `α (w·v_b)(v·v_b) ≠ 0`. -/
theorem second_axis_datum (α β c : ℝ) (k b : Fin 3 → ℝ) :
    let w := crossProduct ax k
    let v := crossProduct k w
    let vb := crossProduct k (crossProduct b k)
    let S : M3 := c • (vecMulVec w v + vecMulVec v w)
    bil (strainOf α β S) k k = 0 ∧ bil (strainOf α β S) k vb = 0 ∧
      bil (strainOf α β S) vb vb = 2 * α * c * (w ⬝ᵥ vb) * (v ⬝ᵥ vb) := by
  intro w v vb S
  have htr : S.trace = 0 := by
    simp [S, w, v, ax, cross_apply, trace, Fin.sum_univ_three, vecMulVec]; ring
  refine ⟨?_, ?_, ?_⟩ <;>
  · unfold bil strainOf; rw [htr]
    simp [S, w, v, vb, ax, cross_apply, vecMulVec, mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- **Two orthogonal axes `e₃` and `e₁`: the degeneracy factor.** `(w·v_b)(v·v_b) = k₀ k₁ k₂ |k|⁴`, so the
second datum vanishes exactly on the three coordinate planes of the frame of the two axes. -/
theorem orthogonal_axes_factor (k : Fin 3 → ℝ) :
    let w := crossProduct ax k
    let v := crossProduct k w
    let vb := crossProduct k (crossProduct ![1, 0, 0] k)
    (w ⬝ᵥ vb) * (v ⬝ᵥ vb) = k 0 * k 1 * k 2 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) ^ 2 := by
  intro w v vb
  simp [w, v, vb, ax, cross_apply, dotProduct, Fin.sum_univ_three]; ring

/-- **A finite Bragg angle sees the missing shear.** The odd azimuthal harmonic of a ring measures the mixed
component `nᵀ ε u` (beam `u = w`, transverse `n`); on the one-axis kernel with `n = v` it is `α c |v|² |w|²`,
nonzero when `α c ≠ 0` and `k ∦ a`. -/
theorem mixed_component_sees_shear (α β c : ℝ) (k : Fin 3 → ℝ) :
    let w := crossProduct ax k
    let v := crossProduct k w
    let S : M3 := c • (vecMulVec w v + vecMulVec v w)
    bil (strainOf α β S) v w = α * c * (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
  intro w v S
  have htr : S.trace = 0 := by
    simp [S, w, v, ax, cross_apply, trace, Fin.sum_univ_three, vecMulVec]; ring
  unfold bil strainOf; rw [htr]
  simp [S, w, v, ax, cross_apply, vecMulVec, mulVec, dotProduct, Fin.sum_univ_three]; ring

end StrainOneAxis

open StrainOneAxis in
#print axioms shear_symbol_invisible
open StrainOneAxis in
#print axioms one_axis_kernel
open StrainOneAxis in
#print axioms adapted_frame
open StrainOneAxis in
#print axioms one_axis_kernel_general
open StrainOneAxis in
#print axioms second_axis_datum
open StrainOneAxis in
#print axioms orthogonal_axes_factor
open StrainOneAxis in
#print axioms mixed_component_sees_shear
