import Mathlib

namespace Illumination

-- Index both transformed pixels by their original sites; t - p is the new site.
theorem twinLag {D : Type*} [AddCommGroup D] [DecidableEq D]
    (A : Finset D) (F : D → ℂ) (t lag : D) (k : ℂ) (hk : k * star k = 1) :
    (∑ p ∈ A, ∑ q ∈ A, if (t-p) - (t-q) = lag then
      (k * star (F p)) * star (k * star (F q)) else 0) =
    ∑ p ∈ A, ∑ q ∈ A, if p-q = lag then F p * star (F q) else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [show (t-q) - (t-p) = p-q by abel]
  split
  · simp only [star_mul, star_star]
    linear_combination F p * star (F q) * hk
  · rfl

-- Polar phases live in any additive commutative group, in particular AddCircle 1.
theorem exchange {G : Type*} [AddCommGroup G] (a b u v : G) :
    let rotation := a + b + u + v
    rotation - b - a - v = u ∧ rotation - a - b - u = v := by
  dsimp
  constructor <;> abel

-- Three nonzero masked pixels. The two known nonzero anchors and the
-- zero diagonal lag force the fourth masked pixel to vanish.
theorem triangle {a b c x y z t : ℂ} (hb : b ≠ 0)
    (hc : c ≠ 0) (hx : x ≠ 0) (h0 : t * star x = 0)
    (h1 : y * star x = b * star a) (h2 : z * star x = c * star a)
    (h3 : z * star y = c * star b) :
    t = 0 ∧ ∃ k : ℂ, k * star k = 1 ∧ x = k*a ∧ y = k*b ∧ z = k*c := by
  have hs : star x ≠ 0 := by simpa using hx
  let k := star a / star x
  have hy : y = k * b := by rw [mul_comm k, show k = star a / star x from rfl, ← mul_div_assoc, eq_div_iff hs]; exact h1
  have hz : z = k * c := by rw [mul_comm k, show k = star a / star x from rfl, ← mul_div_assoc, eq_div_iff hs]; exact h2
  have hbc : c * star b ≠ 0 := mul_ne_zero hc (by simpa using hb)
  have hk : k * star k = 1 := by
    apply mul_right_cancel₀ hbc
    rw [hy, hz, star_mul] at h3
    linear_combination h3
  refine ⟨(mul_eq_zero.mp h0).resolve_right hs, k, hk, ?_, hy, hz⟩
  have he : star k * x = a := by
    dsimp [k]
    simp [hx]
  rw [← he]
  rw [← mul_assoc, hk, one_mul]

-- Full square (1,2,3,4i), with the masked top row known to be positive real.
-- These four equations are its four nonzero lags up to conjugation.
theorem adjacentSquare (x y : ℝ) (z t : ℂ) (hx : 0 < x) (hy : 0 < y)
    (hd : t * x = 4 * Complex.I) (he : z * y = 6)
    (hh : (y : ℂ) * x + t * star z = 2 + 12 * Complex.I)
    (hv : z * x + t * y = 3 + 8 * Complex.I) :
    x = 1 ∧ y = 2 ∧ z = 3 ∧ t = 4 * Complex.I := by
  have hd' := congrArg Complex.re hd
  have he' := congrArg Complex.im he
  simp [Complex.mul_re] at hd'
  simp [Complex.mul_im] at he'
  have ht : t.re = 0 := hd'.resolve_right (ne_of_gt hx)
  have hz : z.im = 0 := he'.resolve_right (ne_of_gt hy)
  have hxy := congrArg Complex.re hh
  have hzx := congrArg Complex.re hv
  have hzy := congrArg Complex.re he
  simp [Complex.mul_re, ht, hz] at hxy hzx hzy
  have hn : z.re ≠ 0 := by intro h; simp [h] at hzy
  have hratio : y = 2*x := by
    apply mul_left_cancel₀ hn
    linear_combination hzy - 2 * hzx
  have hx1 : x = 1 := by rw [hratio] at hxy; nlinarith
  have hy2 : y = 2 := by simp [hratio,hx1]
  refine ⟨hx1, hy2, ?_, ?_⟩
  · apply Complex.ext
    · simpa [hx1] using hzx
    · simpa using hz
  · simpa [hx1] using hd

#print axioms adjacentSquare
#print axioms twinLag
#print axioms exchange
#print axioms triangle
end Illumination
