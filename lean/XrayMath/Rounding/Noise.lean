import XrayMath.Rounding.Instances
import XrayMath.Rounding.Statement2

/-!
# Noise on the grids: within `ε < 1/6` of any real solution
-/

namespace XrayMath.Rounding

open Finset

/-- Kernel statement, certificate, private pixels and coverage at most four give tolerance `1/6`. -/
theorem gridNoise_of_kernel (S : List (ℕ × ℤ)) (M N w n : ℕ) (lam δ : ℕ × ℕ)
    (hk : KernelSpanned S M N w n)
    (hcert : TwoPixel (translate (n := n) S w) (shifted lam w) (shifted δ w))
    (hq : ∀ i j : Fin n, j ≠ i → translate S w j (shifted δ w i) = 0)
    (hp : ∀ i j : Fin n, j ≠ i → translate S w j (shifted lam w i) = 0)
    (hcov : ∀ z, ∑ i : Fin n, |translate S w i z| ≤ 4) :
    GridNoiseTarget S M N w n lam δ (1 / 6) := by
  intro x hx hxg y₀ hy₀g hdata y ε hy hε
  obtain ⟨c, hc⟩ := hk (fun z => y₀ z - x z) (by
      intro z hz; simp [hy₀g z hz, hxg z hz]) (by
      intro v hv t
      have := hdata v hv t
      simp only [lineSum_eq, Finset.sum_sub_distrib] at this ⊢
      linarith)
  set e : ℕ × ℕ → ℝ := fun z => y z - y₀ z
  have hyeq : y = fun z => synth (translate (n := n) S w) x c z + e z := by
    funext z
    simp only [synth, e]
    linarith [hc z]
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hy (0, 0))
  have hstep : ∀ i : Fin n, (6 + 2 * ∑ j, if j < i then |((translate S w j (shifted lam w i) : ℤ) : ℝ)| else 0)
      * ε < 1 := by
    intro i
    have : (∑ j : Fin n, if j < i then |((translate S w j (shifted lam w i) : ℤ) : ℝ)| else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hj
      · rw [hp i j (ne_of_lt hj)]; simp
      · rfl
    rw [this]; linarith
  rw [hyeq]
  funext z
  refine decodeImage_noisy (K := ℝ) hcert hq hx c e ε hy hstep z ?_
  have h4 : (∑ i : Fin n, |((translate S w i z : ℤ) : ℝ)|) ≤ 4 := by
    have := hcov z
    have h' : ((∑ i : Fin n, |translate S w i z| : ℤ) : ℝ) ≤ 4 := by exact_mod_cast this
    simpa [Int.cast_sum, Int.cast_abs] using h'
  nlinarith

/-- Coverage, reduced to the grid (outside it every translate vanishes). -/
theorem coverage_of_check (S : List (ℕ × ℤ)) (M N w n : ℕ)
    (hfit : ∀ i : Fin n, sumA S + (cell w i).1 < M ∧ sumB S + (cell w i).2 < N)
    (hcheck : ∀ z ∈ Finset.range M ×ˢ Finset.range N, ∑ i : Fin n, |translate S w i z| ≤ 4) :
    ∀ z, ∑ i : Fin n, |translate S w i z| ≤ 4 := by
  intro z
  by_cases hz : z.1 < M ∧ z.2 < N
  · exact hcheck z (by simp [hz.1, hz.2])
  · have : ∀ i : Fin n, translate S w i z = 0 := fun i => by
      have := translate_onGrid S M N w i (hfit i) z hz
      simpa using this
    simp [this]

theorem grid55_noise : Grid55NoiseTarget :=
  gridNoise_of_kernel S55 5 5 1 1 (0, 0) (2, 2) kernel55 cert55 (by decide +kernel) (by decide +kernel)
    (coverage_of_check S55 5 5 1 1 (by decide +kernel) (by decide +kernel))

theorem grid79_noise : Grid79NoiseTarget :=
  gridNoise_of_kernel S79 7 9 1 1 (0, 0) (3, 4) kernel79 cert79 (by decide +kernel) (by decide +kernel)
    (coverage_of_check S79 7 9 1 1 (by decide +kernel) (by decide +kernel))

theorem example12_noise : Example12NoiseTarget := fun hk =>
  gridNoise_of_kernel S12 51 51 5 15 (0, 0) (24, 23) hk cert12 private12_q private12_p
    (coverage_of_check S12 51 51 5 15 (by decide +kernel) (by decide +kernel))

end XrayMath.Rounding
