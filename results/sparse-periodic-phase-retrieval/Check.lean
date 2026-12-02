import Mathlib

namespace SparsePeriodic

def signal (a b c d e : ℝ) : Fin 10 → ℝ :=
  ![a,b,c,0,0,d,0,e,0,0]

def pat (x : Fin 10 → ℝ) (h : Fin 10) : ℝ :=
  ∑ j, x j * x (j+h)

-- The half-period sum channel is reflected about site 1.
theorem family_equal (a b c d e : ℝ) :
    let t := (c+e-a-d)/2
    pat (signal (a+t) b (c-t) (d+t) (e-t)) = pat (signal a b c d e) := by
  dsimp only
  funext h
  fin_cases h <;> simp [pat, signal, Fin.sum_univ_succ, Fin.isValue] <;> ring

-- Excludes even a signed permutation of all ten coordinates.
theorem witness_outside (i : Fin 10) :
    (signal 2 4 6 8 10 i)^2 ≠ (signal 5 4 3 11 7 0)^2 := by
  fin_cases i <;> norm_num [signal]

-- Polynomial in the five weights. Its nonzero locus excludes signed permutations.
noncomputable def obstruction (a b c d e : ℝ) : ℝ :=
  ∏ i : Fin 10, ((a+(c+e-a-d)/2)^2 - (signal a b c d e i)^2)

theorem generic_exclusion {a b c d e : ℝ} (h : obstruction a b c d e ≠ 0)
    (i : Fin 10) : (a+(c+e-a-d)/2)^2 ≠ (signal a b c d e i)^2 := by
  intro he
  apply h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr he)

theorem open_nonempty : obstruction 2 4 6 8 10 ≠ 0 := by
  norm_num [obstruction, signal, Fin.prod_univ_succ]

#print axioms generic_exclusion
#print axioms open_nonempty
#print axioms family_equal
#print axioms witness_outside
end SparsePeriodic

namespace SparseTV

-- Twice the sampled cosine, with r = sqrt 2. The two numerators have
-- denominators 16 and 16-K(d), respectively, in the scaled convention.
def cosine2 (r : ℝ) : Fin 8 → ℝ := ![2,r,0,-r,-2,-r,0,r]
def kernel16 (r : ℝ) (j : Fin 8) := (2+cosine2 r j)^2
def plusNum (r : ℝ) (d j : Fin 8) :=
  16-(2-cosine2 r j)*(2-cosine2 r (j-d))
def minusNum (r : ℝ) (d j : Fin 8) := kernel16 r j-kernel16 r (j-d)

theorem strict_duals (r : ℝ) (hr : r^2=2) (hp : 0<r) (d : Fin 8)
    (hd : d=3 ∨ d=4) :
    plusNum r d 0 = 16 ∧ plusNum r d d = 16 ∧
    minusNum r d 0 = 16-kernel16 r d ∧ minusNum r d d = -(16-kernel16 r d) ∧
    ∀ j, j ≠ 0 → j ≠ d →
      |plusNum r d j| < 16 ∧ |minusNum r d j| < 16-kernel16 r d := by
  have bound : r < 3/2 := by nlinarith
  rcases hd with rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [plusNum, minusNum, kernel16, cosine2]
  all_goals
    intro j h0 hd
    fin_cases j <;> norm_num [plusNum, minusNum, kernel16, cosine2, abs_lt] at * <;>
      constructor <;> first | constructor <;> nlinarith | nlinarith

#print axioms strict_duals
end SparseTV

namespace SparseHermitian
def six (a b c : ℂ) : Fin 6 → ℂ := ![a,b,0,c,0,0]
def correlation (x : Fin 6 → ℂ) (h : Fin 6) := ∑ j, x j * star (x (j+h))

theorem twin_six : correlation (six 3 10 (4*Complex.I)) =
    correlation (six 6 5 (8*Complex.I)) := by
  funext h
  fin_cases h <;> simp [correlation, six, Fin.sum_univ_succ, Fin.isValue] <;>
    apply Complex.ext <;> norm_num [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, ← starRingEnd_apply]

#print axioms twin_six
end SparseHermitian
