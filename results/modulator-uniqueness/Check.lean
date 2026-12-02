import Mathlib

namespace Modulator
open ComplexConjugate
-- Polynomial detector convention: each torus coordinate has modulus one.
def wave (a b c d u v : ℂ) : ℂ := a + b*u + c*v + d*u*v

theorem twin (a b c d u v : ℂ) (hu : u * conj u = 1) (hv : v * conj v = 1) :
    wave (conj d) (conj c) (conj b) (conj a) u v =
    u*v * conj (wave a b c d u v) := by
  simp only [wave, map_add, map_mul]
  linear_combination (-(conj b)*v - conj d*(v*conj v))*hu + (-(conj c)*u - conj d)*hv

-- With a and d the calibrated phases on the constrained opposite corners,
-- the common global phase a*d restores both phases and exchanges magnitudes.
theorem exchanged (a d : ℂ) (ha : a * conj a = 1) (hd : d * conj d = 1) :
    (a*d * conj (2*d) * conj a = 2) ∧
    (a*d * conj a * conj d = 1) ∧
    ¬ ∃ t : ℂ, t * 1 = 2 ∧ t * 2 = 1 := by
  have h : a*d * conj a * conj d = 1 := by
    calc
      _ = (a * conj a) * (d * conj d) := by ring
      _ = 1 := by rw [ha, hd]; norm_num
  refine ⟨?_, h, ?_⟩
  · simp only [map_mul, map_ofNat]
    linear_combination 2*h
  · rintro ⟨t, ht, ht'⟩
    simp only [mul_one] at ht
    rw [ht] at ht'
    norm_num at ht'

-- Two-point unitary Fourier, diag(1,-1), inverse Fourier equals a swap.
noncomputable def twoPlane (x y : ℂ) : ℂ × ℂ :=
  (((x+y)-(x-y))/2, ((x+y)+(x-y))/2)

theorem twoSiteAmbiguity :
    (twoPlane 1 Complex.I).1.normSq = (twoPlane 1 (-Complex.I)).1.normSq ∧
    (twoPlane 1 Complex.I).2.normSq = (twoPlane 1 (-Complex.I)).2.normSq ∧
    ¬ ∃ t : ℂ, t*1=1 ∧ t*Complex.I = -Complex.I := by
  have h (x y : ℂ) : twoPlane x y = (y,x) := by
    unfold twoPlane
    congr 1 <;> ring
  simp only [h, Complex.normSq_neg, mul_one]
  norm_num [Complex.ext_iff]
#print axioms twin
#print axioms exchanged
#print axioms twoSiteAmbiguity
end Modulator
