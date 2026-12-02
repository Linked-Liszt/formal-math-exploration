import Mathlib

/-! Exact four-site witness. The rank theorem applies even to non-Hermitian matrices.
The certificate uses the four free lag coordinates a,b,c,d and identities among
the sixteen cubic minors. Indices in Fin 4 use cyclic arithmetic. -/
namespace FourSite
open Complex
open scoped BigOperators ComplexConjugate
set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

def probe : Fin 4 → ℂ := ![1, 1, I, 1+I]

def lag (H : Matrix (Fin 4) (Fin 4) ℂ) (shift : Fin 3) (l : Fin 4) : ℂ :=
  ∑ j : Fin 4, probe (j+l-shift.castSucc) * conj (probe (j-shift.castSucc)) * H (j+l) j

macro "gauss_ring" : tactic =>
  `(tactic| (ring_nf <;> norm_num [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four] <;> ring))

private theorem minor_zero {H : Matrix (Fin 4) (Fin 4) ℂ} (h : H.rank ≤ 2)
    (r c : Fin 3 → Fin 4) : (H.submatrix r c).det = 0 := by
  by_contra hn
  have hr := Matrix.rank_of_det_ne_zero hn
  have hl := (Matrix.rank_submatrix_le H r c).trans h
  rw [hr] at hl
  norm_num at hl

theorem lag_kernel (H : Matrix (Fin 4) (Fin 4) ℂ)
    (hl : ∀ k l, lag H k l = 0) (hr : H.rank ≤ 2) : H = 0 := by
  let a := H 3 3 / 1
  have L00 : 1 * H 0 0 + 1 * H 1 1 + 1 * H 2 2 + 2 * H 3 3 = 0 := by
    have h := hl 0 0
    rw [lag, Fin.sum_univ_four] at h
    change 1 * conj 1 * H 0 0 + 1 * conj 1 * H 1 1 + I * conj I * H 2 2 + (1+I) * conj (1+I) * H 3 3 = 0 at h
    simp only [map_one, map_add, Complex.conj_I] at h
    linear_combination (norm := gauss_ring) h
  have L01 : 2 * H 0 0 + 1 * H 1 1 + 1 * H 2 2 + 1 * H 3 3 = 0 := by
    have h := hl 1 0
    rw [lag, Fin.sum_univ_four] at h
    change (1+I) * conj (1+I) * H 0 0 + 1 * conj 1 * H 1 1 + 1 * conj 1 * H 2 2 + I * conj I * H 3 3 = 0 at h
    simp only [map_one, map_add, Complex.conj_I] at h
    linear_combination (norm := gauss_ring) h
  have L02 : 1 * H 0 0 + 2 * H 1 1 + 1 * H 2 2 + 1 * H 3 3 = 0 := by
    have h := hl 2 0
    rw [lag, Fin.sum_univ_four] at h
    change I * conj I * H 0 0 + (1+I) * conj (1+I) * H 1 1 + 1 * conj 1 * H 2 2 + 1 * conj 1 * H 3 3 = 0 at h
    simp only [map_one, map_add, Complex.conj_I] at h
    linear_combination (norm := gauss_ring) h
  have E00 : H 0 0 = 1 * a := by
    dsimp only [a]
    linear_combination (norm := gauss_ring) (-1) * L00 + 1 * L01 + 0 * L02
  have E11 : H 1 1 = 1 * a := by
    dsimp only [a]
    linear_combination (norm := gauss_ring) (-1) * L00 + 0 * L01 + 1 * L02
  have E22 : H 2 2 = (-4) * a := by
    dsimp only [a]
    linear_combination (norm := gauss_ring) 3 * L00 + (-1) * L01 + (-1) * L02
  have E33 : H 3 3 = 1 * a := by
    dsimp only [a]
    ring
  let b := H 0 3 / 17
  have L10 : 1 * H 1 0 + (1 * I) * H 2 1 + (1 + -1 * I) * H 3 2 + (1 + -1 * I) * H 0 3 = 0 := by
    have h := hl 0 1
    rw [lag, Fin.sum_univ_four] at h
    change 1 * conj 1 * H 1 0 + I * conj 1 * H 2 1 + (1+I) * conj I * H 3 2 + 1 * conj (1+I) * H 0 3 = 0 at h
    simp only [map_one, map_add, Complex.conj_I] at h
    linear_combination (norm := gauss_ring) h
  have L11 : (1 + -1 * I) * H 1 0 + 1 * H 2 1 + (1 * I) * H 3 2 + (1 + -1 * I) * H 0 3 = 0 := by
    have h := hl 1 1
    rw [lag, Fin.sum_univ_four] at h
    change 1 * conj (1+I) * H 1 0 + 1 * conj 1 * H 2 1 + I * conj 1 * H 3 2 + (1+I) * conj I * H 0 3 = 0 at h
    simp only [map_one, map_add, Complex.conj_I] at h
    linear_combination (norm := gauss_ring) h
  have L12 : (1 + -1 * I) * H 1 0 + (1 + -1 * I) * H 2 1 + 1 * H 3 2 + (1 * I) * H 0 3 = 0 := by
    have h := hl 2 1
    rw [lag, Fin.sum_univ_four] at h
    change (1+I) * conj I * H 1 0 + 1 * conj (1+I) * H 2 1 + 1 * conj 1 * H 3 2 + I * conj 1 * H 0 3 = 0 at h
    simp only [map_one, map_add, Complex.conj_I] at h
    linear_combination (norm := gauss_ring) h
  have E10 : H 1 0 = (-26 + -19 * I) * b := by
    dsimp only [b]
    linear_combination (norm := gauss_ring) (1/17 + 4/17 * I) * L10 + (3/17 + 12/17 * I) * L11 + (7/17 + -6/17 * I) * L12
  have E21 : H 2 1 = (35 + 4 * I) * b := by
    dsimp only [b]
    linear_combination (norm := gauss_ring) (-2/17 + -8/17 * I) * L10 + (-6/17 + -7/17 * I) * L11 + (3/17 + 12/17 * I) * L12
  have E32 : H 3 2 = (6 + 7 * I) * b := by
    dsimp only [b]
    linear_combination (norm := gauss_ring) (5/17 + 3/17 * I) * L10 + (-2/17 + -8/17 * I) * L11 + (1/17 + 4/17 * I) * L12
  have E03 : H 0 3 = 17 * b := by
    dsimp only [b]
    ring
  let c := H 1 3 / 1
  have L20 : (1 * I) * H 2 0 + (1 + 1 * I) * H 3 1 + (-1 * I) * H 0 2 + (1 + -1 * I) * H 1 3 = 0 := by
    have h := hl 0 2
    rw [lag, Fin.sum_univ_four] at h
    change I * conj 1 * H 2 0 + (1+I) * conj 1 * H 3 1 + 1 * conj I * H 0 2 + 1 * conj (1+I) * H 1 3 = 0 at h
    simp only [map_one, map_add, Complex.conj_I] at h
    linear_combination (norm := gauss_ring) h
  have L21 : (1 + -1 * I) * H 2 0 + (1 * I) * H 3 1 + (1 + 1 * I) * H 0 2 + (-1 * I) * H 1 3 = 0 := by
    have h := hl 1 2
    rw [lag, Fin.sum_univ_four] at h
    change 1 * conj (1+I) * H 2 0 + I * conj 1 * H 3 1 + (1+I) * conj 1 * H 0 2 + 1 * conj I * H 1 3 = 0 at h
    simp only [map_one, map_add, Complex.conj_I] at h
    linear_combination (norm := gauss_ring) h
  have L22 : (-1 * I) * H 2 0 + (1 + -1 * I) * H 3 1 + (1 * I) * H 0 2 + (1 + 1 * I) * H 1 3 = 0 := by
    have h := hl 2 2
    rw [lag, Fin.sum_univ_four] at h
    change 1 * conj I * H 2 0 + 1 * conj (1+I) * H 3 1 + I * conj 1 * H 0 2 + (1+I) * conj 1 * H 1 3 = 0 at h
    simp only [map_one, map_add, Complex.conj_I] at h
    linear_combination (norm := gauss_ring) h
  have E20 : H 2 0 = (1 + 2 * I) * c := by
    dsimp only [c]
    linear_combination (norm := gauss_ring) (-3/4 * I) * L20 + 1/2 * L21 + (-1/2 + -1/4 * I) * L22
  have E31 : H 3 1 = (-1) * c := by
    dsimp only [c]
    linear_combination (norm := gauss_ring) 1/2 * L20 + 0 * L21 + 1/2 * L22
  have E02 : H 0 2 = (-1 + 2 * I) * c := by
    dsimp only [c]
    linear_combination (norm := gauss_ring) (1/2 + -1/4 * I) * L20 + 1/2 * L21 + (-3/4 * I) * L22
  have E13 : H 1 3 = 1 * c := by
    dsimp only [c]
    ring
  let d := H 2 3 / 5
  have L30 : (1 + 1 * I) * H 3 0 + 1 * H 0 1 + (-1 * I) * H 1 2 + (1 + 1 * I) * H 2 3 = 0 := by
    have h := hl 0 3
    rw [lag, Fin.sum_univ_four] at h
    change (1+I) * conj 1 * H 3 0 + 1 * conj 1 * H 0 1 + 1 * conj I * H 1 2 + I * conj (1+I) * H 2 3 = 0 at h
    simp only [map_one, map_add, Complex.conj_I] at h
    linear_combination (norm := gauss_ring) h
  have L31 : (1 + 1 * I) * H 3 0 + (1 + 1 * I) * H 0 1 + 1 * H 1 2 + (-1 * I) * H 2 3 = 0 := by
    have h := hl 1 3
    rw [lag, Fin.sum_univ_four] at h
    change I * conj (1+I) * H 3 0 + (1+I) * conj 1 * H 0 1 + 1 * conj 1 * H 1 2 + 1 * conj I * H 2 3 = 0 at h
    simp only [map_one, map_add, Complex.conj_I] at h
    linear_combination (norm := gauss_ring) h
  have L32 : (-1 * I) * H 3 0 + (1 + 1 * I) * H 0 1 + (1 + 1 * I) * H 1 2 + 1 * H 2 3 = 0 := by
    have h := hl 2 3
    rw [lag, Fin.sum_univ_four] at h
    change 1 * conj I * H 3 0 + I * conj (1+I) * H 0 1 + (1+I) * conj 1 * H 1 2 + 1 * conj 1 * H 2 3 = 0 at h
    simp only [map_one, map_add, Complex.conj_I] at h
    linear_combination (norm := gauss_ring) h
  have E30 : H 3 0 = (6 + 7 * I) * d := by
    dsimp only [d]
    linear_combination (norm := gauss_ring) (-3/5 + -1/5 * I) * L30 + (4/5 + -2/5 * I) * L31 + (-2/5 + 1/5 * I) * L32
  have E01 : H 0 1 = (-17 + -4 * I) * d := by
    dsimp only [d]
    linear_combination (norm := gauss_ring) (6/5 + -3/5 * I) * L30 + (-3/5 + 4/5 * I) * L31 + (4/5 + -2/5 * I) * L32
  have E12 : H 1 2 = (14 + 13 * I) * d := by
    dsimp only [d]
    linear_combination (norm := gauss_ring) (-7/5 + 1/5 * I) * L30 + (6/5 + -3/5 * I) * L31 + (-3/5 + -1/5 * I) * L32
  have E23 : H 2 3 = 5 * d := by
    dsimp only [d]
    ring
  have M00 : (-4) * a^3 + (1026 + 1197 * I) * a^1 * b^1 * d^1 + 5 * a^1 * c^2 + (2372 + -899 * I) * b^2 * c^1 + (368 + -649 * I) * c^1 * d^2 = 0 := by
    have h := minor_zero hr ![0, 1, 2] ![0, 1, 2]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply] at h
    change H 0 0 * H 1 1 * H 2 2 - H 0 0 * H 1 2 * H 2 1 - H 0 1 * H 1 0 * H 2 2 + H 0 1 * H 1 2 * H 2 0 + H 0 2 * H 1 0 * H 2 1 - H 0 2 * H 1 1 * H 2 0 = 0 at h
    rw [E00, E01, E02, E10, E11, E12, E20, E21, E22] at h
    linear_combination (norm := gauss_ring) h
  have M01 : 5 * a^2 * d^1 + (-52 + -38 * I) * a^1 * b^1 * c^1 + (-14178 + -13073 * I) * b^3 + (-1830 + -2135 * I) * b^1 * d^2 + (-9 + -38 * I) * c^2 * d^1 = 0 := by
    have h := minor_zero hr ![0, 1, 2] ![0, 1, 3]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply] at h
    change H 0 0 * H 1 1 * H 2 3 - H 0 0 * H 1 3 * H 2 1 - H 0 1 * H 1 0 * H 2 3 + H 0 1 * H 1 3 * H 2 0 + H 0 3 * H 1 0 * H 2 1 - H 0 3 * H 1 1 * H 2 0 = 0 at h
    rw [E00, E01, E03, E10, E11, E13, E20, E21, E23] at h
    linear_combination (norm := gauss_ring) h
  have M02 : 4 * a^2 * c^1 + (1768 + 1292 * I) * a^1 * b^2 + (70 + 65 * I) * a^1 * d^2 + (-116 + -532 * I) * b^1 * c^1 * d^1 + (-5) * c^3 = 0 := by
    have h := minor_zero hr ![0, 1, 2] ![0, 2, 3]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply] at h
    change H 0 0 * H 1 2 * H 2 3 - H 0 0 * H 1 3 * H 2 2 - H 0 2 * H 1 0 * H 2 3 + H 0 2 * H 1 3 * H 2 0 + H 0 3 * H 1 0 * H 2 2 - H 0 3 * H 1 2 * H 2 0 = 0 at h
    rw [E00, E02, E03, E10, E12, E13, E20, E22, E23] at h
    linear_combination (norm := gauss_ring) h
  have M03 : (-68) * a^2 * b^1 + (-63 + -26 * I) * a^1 * c^1 * d^1 + (-7446 + -8687 * I) * b^2 * d^1 + (-43 + 66 * I) * b^1 * c^2 + (-930 + -1385 * I) * d^3 = 0 := by
    have h := minor_zero hr ![0, 1, 2] ![1, 2, 3]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply] at h
    change H 0 1 * H 1 2 * H 2 3 - H 0 1 * H 1 3 * H 2 2 - H 0 2 * H 1 1 * H 2 3 + H 0 2 * H 1 3 * H 2 1 + H 0 3 * H 1 1 * H 2 2 - H 0 3 * H 1 2 * H 2 1 = 0 at h
    rw [E01, E02, E03, E11, E12, E13, E21, E22, E23] at h
    linear_combination (norm := gauss_ring) h
  have M10 : (6 + 7 * I) * a^2 * b^1 + (34 + 8 * I) * a^1 * c^1 * d^1 + (793 + -5124 * I) * b^2 * d^1 + (-64 + 33 * I) * b^1 * c^2 + (823 + -2964 * I) * d^3 = 0 := by
    have h := minor_zero hr ![0, 1, 3] ![0, 1, 2]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply] at h
    change H 0 0 * H 1 1 * H 3 2 - H 0 0 * H 1 2 * H 3 1 - H 0 1 * H 1 0 * H 3 2 + H 0 1 * H 1 2 * H 3 0 + H 0 2 * H 1 0 * H 3 1 - H 0 2 * H 1 1 * H 3 0 = 0 at h
    rw [E00, E01, E02, E10, E11, E12, E30, E31, E32] at h
    linear_combination (norm := gauss_ring) h
  have M11 : 1 * a^3 + (-468 + -546 * I) * a^1 * b^1 * d^1 + 1 * a^1 * c^2 + (442 + 323 * I) * b^2 * c^1 + (-74 + -143 * I) * c^1 * d^2 = 0 := by
    have h := minor_zero hr ![0, 1, 3] ![0, 1, 3]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply] at h
    change H 0 0 * H 1 1 * H 3 3 - H 0 0 * H 1 3 * H 3 1 - H 0 1 * H 1 0 * H 3 3 + H 0 1 * H 1 3 * H 3 0 + H 0 3 * H 1 0 * H 3 1 - H 0 3 * H 1 1 * H 3 0 = 0 at h
    rw [E00, E01, E03, E10, E11, E13, E30, E31, E33] at h
    linear_combination (norm := gauss_ring) h
  have M12 : (14 + 13 * I) * a^2 * d^1 + (-70 + 26 * I) * a^1 * b^1 * c^1 + (-391 + -5032 * I) * b^3 + (119 + -2992 * I) * b^1 * d^2 + (-20 + 5 * I) * c^2 * d^1 = 0 := by
    have h := minor_zero hr ![0, 1, 3] ![0, 2, 3]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply] at h
    change H 0 0 * H 1 2 * H 3 3 - H 0 0 * H 1 3 * H 3 2 - H 0 2 * H 1 0 * H 3 3 + H 0 2 * H 1 3 * H 3 0 + H 0 3 * H 1 0 * H 3 2 - H 0 3 * H 1 2 * H 3 0 = 0 at h
    rw [E00, E02, E03, E10, E12, E13, E30, E32, E33] at h
    linear_combination (norm := gauss_ring) h
  have M13 : (1 + -2 * I) * a^2 * c^1 + (102 + 119 * I) * a^1 * b^2 + (-186 + -277 * I) * a^1 * d^2 + (312 + 364 * I) * b^1 * c^1 * d^1 + (1 + -2 * I) * c^3 = 0 := by
    have h := minor_zero hr ![0, 1, 3] ![1, 2, 3]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply] at h
    change H 0 1 * H 1 2 * H 3 3 - H 0 1 * H 1 3 * H 3 2 - H 0 2 * H 1 1 * H 3 3 + H 0 2 * H 1 3 * H 3 1 + H 0 3 * H 1 1 * H 3 2 - H 0 3 * H 1 2 * H 3 1 = 0 at h
    rw [E01, E02, E03, E11, E12, E13, E31, E32, E33] at h
    linear_combination (norm := gauss_ring) h
  have M20 : (-4) * a^2 * c^1 + (182 + 269 * I) * a^1 * b^2 + (296 + 572 * I) * a^1 * d^2 + (508 + 196 * I) * b^1 * c^1 * d^1 + 5 * c^3 = 0 := by
    have h := minor_zero hr ![0, 2, 3] ![0, 1, 2]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply] at h
    change H 0 0 * H 2 1 * H 3 2 - H 0 0 * H 2 2 * H 3 1 - H 0 1 * H 2 0 * H 3 2 + H 0 1 * H 2 2 * H 3 0 + H 0 2 * H 2 0 * H 3 1 - H 0 2 * H 2 1 * H 3 0 = 0 at h
    rw [E00, E01, E02, E20, E21, E22, E30, E31, E32] at h
    linear_combination (norm := gauss_ring) h
  have M21 : (35 + 4 * I) * a^2 * b^1 + (14 + 38 * I) * a^1 * c^1 * d^1 + (-3094 + -4573 * I) * b^2 * d^1 + (-17 + -34 * I) * b^1 * c^2 + (-370 + -715 * I) * d^3 = 0 := by
    have h := minor_zero hr ![0, 2, 3] ![0, 1, 3]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply] at h
    change H 0 0 * H 2 1 * H 3 3 - H 0 0 * H 2 3 * H 3 1 - H 0 1 * H 2 0 * H 3 3 + H 0 1 * H 2 3 * H 3 0 + H 0 3 * H 2 0 * H 3 1 - H 0 3 * H 2 1 * H 3 0 = 0 at h
    rw [E00, E01, E03, E20, E21, E23, E30, E31, E33] at h
    linear_combination (norm := gauss_ring) h
  have M22 : (-4) * a^3 + (378 + 441 * I) * a^1 * b^1 * d^1 + 5 * a^1 * c^2 + (-136 + 323 * I) * b^2 * c^1 + (-100 + 25 * I) * c^1 * d^2 = 0 := by
    have h := minor_zero hr ![0, 2, 3] ![0, 2, 3]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply] at h
    change H 0 0 * H 2 2 * H 3 3 - H 0 0 * H 2 3 * H 3 2 - H 0 2 * H 2 0 * H 3 3 + H 0 2 * H 2 3 * H 3 0 + H 0 3 * H 2 0 * H 3 2 - H 0 3 * H 2 2 * H 3 0 = 0 at h
    rw [E00, E02, E03, E20, E22, E23, E30, E32, E33] at h
    linear_combination (norm := gauss_ring) h
  have M23 : (68 + 16 * I) * a^2 * d^1 + (-25 + -66 * I) * a^1 * b^1 * c^1 + (3094 + 4573 * I) * b^3 + (370 + 715 * I) * b^1 * d^2 + (5 + -10 * I) * c^2 * d^1 = 0 := by
    have h := minor_zero hr ![0, 2, 3] ![1, 2, 3]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply] at h
    change H 0 1 * H 2 2 * H 3 3 - H 0 1 * H 2 3 * H 3 2 - H 0 2 * H 2 1 * H 3 3 + H 0 2 * H 2 3 * H 3 1 + H 0 3 * H 2 1 * H 3 2 - H 0 3 * H 2 2 * H 3 1 = 0 at h
    rw [E01, E02, E03, E21, E22, E23, E31, E32, E33] at h
    linear_combination (norm := gauss_ring) h
  have M30 : (-24 + -28 * I) * a^2 * d^1 + (112 + 57 * I) * a^1 * b^1 * c^1 + (379 + -10452 * I) * b^3 + (949 + -6132 * I) * b^1 * d^2 + (12 + -41 * I) * c^2 * d^1 = 0 := by
    have h := minor_zero hr ![1, 2, 3] ![0, 1, 2]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply] at h
    change H 1 0 * H 2 1 * H 3 2 - H 1 0 * H 2 2 * H 3 1 - H 1 1 * H 2 0 * H 3 2 + H 1 1 * H 2 2 * H 3 0 + H 1 2 * H 2 0 * H 3 1 - H 1 2 * H 2 1 * H 3 0 = 0 at h
    rw [E10, E11, E12, E20, E21, E22, E30, E31, E32] at h
    linear_combination (norm := gauss_ring) h
  have M31 : (-1 + -2 * I) * a^2 * c^1 + (-834 + -769 * I) * a^1 * b^2 + (30 + 35 * I) * a^1 * d^2 + (-312 + -364 * I) * b^1 * c^1 * d^1 + (-1 + -2 * I) * c^3 = 0 := by
    have h := minor_zero hr ![1, 2, 3] ![0, 1, 3]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply] at h
    change H 1 0 * H 2 1 * H 3 3 - H 1 0 * H 2 3 * H 3 1 - H 1 1 * H 2 0 * H 3 3 + H 1 1 * H 2 3 * H 3 0 + H 1 3 * H 2 0 * H 3 1 - H 1 3 * H 2 1 * H 3 0 = 0 at h
    rw [E10, E11, E13, E20, E21, E23, E30, E31, E33] at h
    linear_combination (norm := gauss_ring) h
  have M32 : (104 + 76 * I) * a^2 * b^1 + (36 + -13 * I) * a^1 * c^1 * d^1 + (115 + 1480 * I) * b^2 * d^1 + (-8 + 19 * I) * b^1 * c^2 + (-35 + 880 * I) * d^3 = 0 := by
    have h := minor_zero hr ![1, 2, 3] ![0, 2, 3]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply] at h
    change H 1 0 * H 2 2 * H 3 3 - H 1 0 * H 2 3 * H 3 2 - H 1 2 * H 2 0 * H 3 3 + H 1 2 * H 2 3 * H 3 0 + H 1 3 * H 2 0 * H 3 2 - H 1 3 * H 2 2 * H 3 0 = 0 at h
    rw [E10, E12, E13, E20, E22, E23, E30, E32, E33] at h
    linear_combination (norm := gauss_ring) h
  have M33 : (-4) * a^3 + (-468 + -546 * I) * a^1 * b^1 * d^1 + (-4) * a^1 * c^2 + (182 + 269 * I) * b^2 * c^1 + (-70 + -65 * I) * c^1 * d^2 = 0 := by
    have h := minor_zero hr ![1, 2, 3] ![1, 2, 3]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply] at h
    change H 1 1 * H 2 2 * H 3 3 - H 1 1 * H 2 3 * H 3 2 - H 1 2 * H 2 1 * H 3 3 + H 1 2 * H 2 3 * H 3 1 + H 1 3 * H 2 1 * H 3 2 - H 1 3 * H 2 2 * H 3 1 = 0 at h
    rw [E11, E12, E13, E21, E22, E23, E31, E32, E33] at h
    linear_combination (norm := gauss_ring) h
  have Z0 : a ^ 4 = 0 := by
    linear_combination (norm := gauss_ring) 85393/538200 * a * M00 +
      (-23126/40365 + -259/276 * I) * b * M01 +
      (-31679/269100 + 1099/15525 * I) * c * M02 +
      (-31679/22425 + -221753/134550 * I) * d * M03 +
      (31679/53820 + 7693/80730 * I) * d * M10 +
      5/9 * a * M11 +
      (3264751/807300 + 35333/31050 * I) * b * M12 +
      (-31679/269100 + 1099/15525 * I) * c * M20 +
      (382634/201825 + 1020077/807300 * I) * d * M21 +
      (-145193/538200) * a * M22
  have V0 : a = 0 := (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp Z0
  have Z1 : b ^ 4 = 0 := by
    linear_combination (norm := gauss_ring) (890978501/617866508906400 + 1160031/792136549880 * I) * a * M00 +
      (-2011943317/87228213022080 + 82690877/2012958762048 * I) * b * M01 +
      (-1050391099/347549911259850 + 1044408353/285169157956800 * I) * c * M02 +
      (2023223/592582968900 + 832851353/81776449708200 * I) * d * M03 +
      (-135340871/18232126492320 + 322448941/24309501989760 * I) * d * M10 +
      (-19295339/335149384050 + 37196489/1649966198400 * I) * b * M12 +
      (-1050391099/347549911259850 + 1044408353/285169157956800 * I) * c * M20 +
      (12209783/266318582400 + -5060647/133159291200 * I) * d * M21 +
      (-890978501/617866508906400 + -1160031/792136549880 * I) * a * M22
  have V1 : b = 0 := (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp Z1
  have Z2 : c ^ 4 = 0 := by
    linear_combination (norm := gauss_ring) 122053/538200 * a * M00 +
      (300347/322920 + -16/23 * I) * b * M01 +
      (-24659/269100 + 17461/62100 * I) * c * M02 +
      (2251/22425 + 15757/134550 * I) * d * M03 +
      (-2251/53820 + 202957/322920 * I) * d * M10 +
      16/45 * a * M11 +
      (-642269/807300 + 542267/124200 * I) * b * M12 +
      (29161/269100 + 17461/62100 * I) * c * M20 +
      (2449357/1614600 + -377122/201825 * I) * d * M21 +
      (-74213/538200) * a * M22
  have V2 : c = 0 := (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp Z2
  have Z3 : d ^ 4 = 0 := by
    linear_combination (norm := gauss_ring) (-49808227/4623586500000 + 627619/29638375000 * I) * a * M00 +
      (-1519315517/11096607600000 + 387540857/1280377800000 * I) * b * M01 +
      (-2407591/42635531250 + -741619/34983000000 * I) * c * M02 +
      (-42438971/346768987500 + -43689043/2080613925000 * I) * d * M03 +
      (231383/5931900000 + 45859141/181911600000 * I) * d * M10 +
      (-1049649343/2600767406250 + -15409090547/12803778000000 * I) * b * M12 +
      (-2407591/42635531250 + -741619/34983000000 * I) * c * M20 +
      (25350563/109146960000 + 16935917/54573480000 * I) * d * M21 +
      (49808227/4623586500000 + -627619/29638375000 * I) * a * M22
  have V3 : d = 0 := (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp Z3
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact (E00).trans (by rw [V0, mul_zero]; rfl)
  · exact (E01).trans (by rw [V3, mul_zero]; rfl)
  · exact (E02).trans (by rw [V2, mul_zero]; rfl)
  · exact (E03).trans (by rw [V1, mul_zero]; rfl)
  · exact (E10).trans (by rw [V1, mul_zero]; rfl)
  · exact (E11).trans (by rw [V0, mul_zero]; rfl)
  · exact (E12).trans (by rw [V3, mul_zero]; rfl)
  · exact (E13).trans (by rw [V2, mul_zero]; rfl)
  · exact (E20).trans (by rw [V2, mul_zero]; rfl)
  · exact (E21).trans (by rw [V1, mul_zero]; rfl)
  · exact (E22).trans (by rw [V0, mul_zero]; rfl)
  · exact (E23).trans (by rw [V3, mul_zero]; rfl)
  · exact (E30).trans (by rw [V3, mul_zero]; rfl)
  · exact (E31).trans (by rw [V2, mul_zero]; rfl)
  · exact (E32).trans (by rw [V1, mul_zero]; rfl)
  · exact (E33).trans (by rw [V0, mul_zero]; rfl)

#print axioms lag_kernel

/-- The table of exp(-2π i m/4). -/
def character : Fin 4 → ℂ := ![1, -I, -1, I]

def amplitude (u : Fin 4 → ℂ) (k : Fin 4) : ℂ :=
  ∑ j, character (k*j) * u j

def illuminated (x : Fin 4 → ℂ) (s : Fin 3) (j : Fin 4) : ℂ :=
  probe (j-s.castSucc) * x j

noncomputable def intensity (x : Fin 4 → ℂ) (s : Fin 3) (k : Fin 4) : ℝ :=
  ‖amplitude (illuminated x s) k‖ ^ 2

private theorem autocorrelation (u v : Fin 4 → ℂ)
    (h : ∀ k, ‖amplitude u k‖ ^ 2 = ‖amplitude v k‖ ^ 2) (l : Fin 4) :
    (∑ j, (u (j+l) * conj (u j) - v (j+l) * conj (v j))) = 0 := by
  have hh (k : Fin 4) : amplitude u k * conj (amplitude u k) =
      amplitude v k * conj (amplitude v k) := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, h]

  have h0 := hh 0
  simp only [amplitude, Fin.sum_univ_four] at h0
  change (1 * u 0 + 1 * u 1 + 1 * u 2 + 1 * u 3) * conj (1 * u 0 + 1 * u 1 + 1 * u 2 + 1 * u 3) = (1 * v 0 + 1 * v 1 + 1 * v 2 + 1 * v 3) * conj (1 * v 0 + 1 * v 1 + 1 * v 2 + 1 * v 3) at h0
  have h1 := hh 1
  simp only [amplitude, Fin.sum_univ_four] at h1
  change (1 * u 0 + (-I) * u 1 + (-1) * u 2 + I * u 3) * conj (1 * u 0 + (-I) * u 1 + (-1) * u 2 + I * u 3) = (1 * v 0 + (-I) * v 1 + (-1) * v 2 + I * v 3) * conj (1 * v 0 + (-I) * v 1 + (-1) * v 2 + I * v 3) at h1
  have h2 := hh 2
  simp only [amplitude, Fin.sum_univ_four] at h2
  change (1 * u 0 + (-1) * u 1 + 1 * u 2 + (-1) * u 3) * conj (1 * u 0 + (-1) * u 1 + 1 * u 2 + (-1) * u 3) = (1 * v 0 + (-1) * v 1 + 1 * v 2 + (-1) * v 3) * conj (1 * v 0 + (-1) * v 1 + 1 * v 2 + (-1) * v 3) at h2
  have h3 := hh 3
  simp only [amplitude, Fin.sum_univ_four] at h3
  change (1 * u 0 + I * u 1 + (-1) * u 2 + (-I) * u 3) * conj (1 * u 0 + I * u 1 + (-1) * u 2 + (-I) * u 3) = (1 * v 0 + I * v 1 + (-1) * v 2 + (-I) * v 3) * conj (1 * v 0 + I * v 1 + (-1) * v 2 + (-I) * v 3) at h3
  simp only [map_add, map_mul, map_neg, map_one, Complex.conj_I] at h0 h1 h2 h3
  rw [Fin.sum_univ_four]
  fin_cases l
  · change (u 0 * conj (u 0) - v 0 * conj (v 0)) + (u 1 * conj (u 1) - v 1 * conj (v 1)) + (u 2 * conj (u 2) - v 2 * conj (v 2)) + (u 3 * conj (u 3) - v 3 * conj (v 3)) = 0
    linear_combination (norm := gauss_ring) (1 / 4) * h0 + (1 / 4) * h1 + (1 / 4) * h2 + (1 / 4) * h3
  · change (u 1 * conj (u 0) - v 1 * conj (v 0)) + (u 2 * conj (u 1) - v 2 * conj (v 1)) + (u 3 * conj (u 2) - v 3 * conj (v 2)) + (u 0 * conj (u 3) - v 0 * conj (v 3)) = 0
    linear_combination (norm := gauss_ring) (1 / 4) * h0 + (I / 4) * h1 + ((-1) / 4) * h2 + ((-I) / 4) * h3
  · change (u 2 * conj (u 0) - v 2 * conj (v 0)) + (u 3 * conj (u 1) - v 3 * conj (v 1)) + (u 0 * conj (u 2) - v 0 * conj (v 2)) + (u 1 * conj (u 3) - v 1 * conj (v 3)) = 0
    linear_combination (norm := gauss_ring) (1 / 4) * h0 + ((-1) / 4) * h1 + (1 / 4) * h2 + ((-1) / 4) * h3
  · change (u 3 * conj (u 0) - v 3 * conj (v 0)) + (u 0 * conj (u 1) - v 0 * conj (v 1)) + (u 1 * conj (u 2) - v 1 * conj (v 2)) + (u 2 * conj (u 3) - v 2 * conj (v 3)) = 0
    linear_combination (norm := gauss_ring) (1 / 4) * h0 + ((-I) / 4) * h1 + ((-1) / 4) * h2 + (I / 4) * h3

private def delta (x y : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => x i * conj (x j) - y i * conj (y j)

private theorem delta_rank (x y : Fin 4 → ℂ) : (delta x y).rank ≤ 2 := by
  let A : Matrix (Fin 4) (Fin 2) ℂ := fun i => ![x i, y i]
  let B : Matrix (Fin 2) (Fin 4) ℂ := fun i j => ![conj (x j), -conj (y j)] i
  have eq : delta x y = A * B := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change x i * conj (x j) - y i * conj (y j) = x i * conj (x j) + y i * (-conj (y j))
    ring
  rw [eq]
  exact (Matrix.rank_mul_le_left A B).trans A.rank_le_width

/-- Three translated masks recover every object up to a unimodular scalar. -/
theorem phase_retrieval (x y : Fin 4 → ℂ)
    (h : ∀ s k, intensity x s k = intensity y s k) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ j, x j = c * y j := by
  have hl (s : Fin 3) (l : Fin 4) : lag (delta x y) s l = 0 := by
    rw [← autocorrelation (illuminated x s) (illuminated y s) (h s) l]
    apply Finset.sum_congr rfl
    intro j _
    simp only [illuminated, map_mul, delta]
    ring
  have hz := lag_kernel (delta x y) hl (delta_rank x y)
  have eq (i j : Fin 4) : x i * conj (x j) = y i * conj (y j) :=
    sub_eq_zero.mp (congrFun (congrFun hz i) j)
  have norms (i : Fin 4) : ‖x i‖ = ‖y i‖ := by
    have hd := eq i i
    rw [Complex.mul_conj, Complex.mul_conj, Complex.ofReal_inj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hd
    nlinarith [norm_nonneg (x i), norm_nonneg (y i)]
  by_cases h0 : ∀ j, x j = 0
  · refine ⟨1, norm_one, fun j => ?_⟩
    have hj := (norms j).symm
    simp [h0] at hj
    simp [h0, hj]
  · push Not at h0
    obtain ⟨j, hj⟩ := h0
    have hc : conj (x j) ≠ 0 := by simpa using hj
    refine ⟨conj (y j) / conj (x j), ?_, fun i => ?_⟩
    · rw [norm_div, RCLike.norm_conj, RCLike.norm_conj, ← norms]
      exact div_self (norm_ne_zero_iff.mpr hj)
    · field_simp [hc]
      linear_combination eq i j

#print axioms phase_retrieval
end FourSite
