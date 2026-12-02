import XrayMath.Rounding.Instances

/-!
# The decoder evaluated by the kernel over `ℚ` on inputs where the published recipes fail

The decoder is computable over `ℚ`; these are `decide +kernel` evaluations (no `native_decide`). That the given
coefficients are those of the minimum-norm solution is computed exactly outside Lean (`verify.py`); here they are
just data.
-/

namespace XrayMath.Rounding

open Finset

/-- 7 × 9: the image marking the eight `+1` pixels of the ghost. -/
def binary79 (z : ℕ × ℕ) : ℤ := if translate (n := 1) S79 1 0 z = 1 then 1 else 0

/-- Its minimum-norm (central) solution `b - (4/9) g`. -/
def central79 : ℕ × ℕ → ℚ := synth (translate (n := 1) S79 1) binary79 (fun _ => -4 / 9)

/-- Plain rounding of the central solution is wrong at the double pixel (8/9 at a true 0), and the 2024 formula
returns `-1/9`; the two-pixel decoder returns the coefficient `-4/9` and the image. -/
theorem demo79 :
    central79 (3, 4) = 8 / 9 ∧ binary79 (3, 4) = 0 ∧ central79 (3, 4) - round (central79 (3, 4)) = -1 / 9 ∧
    decodeCoeffs (translate (n := 1) S79 1) (shifted (0, 0) 1) (shifted (3, 4) 1) central79 = (fun _ => -4 / 9) ∧
    ∀ z ∈ Finset.range 7 ×ˢ Finset.range 9,
      decodeImage (translate (n := 1) S79 1) (shifted (0, 0) 1) (shifted (3, 4) 1) central79 z = binary79 z := by
  decide +kernel

/-- Example 12 (51 × 51): the coordinator's 13-pixel image. -/
def image12 (z : ℕ × ℕ) : ℤ :=
  if z ∈ [(2, 0), (3, 7), (5, 5), (10, 8), (16, 17), (23, 18), (24, 25), (31, 26), (32, 33), (42, 38), (43, 45),
    (45, 43), (50, 46)] then 1 else 0

/-- Coefficients of its minimum-norm solution: `40/77` on translate `(0,2)`, `-26/77` on translate `(2,0)`. -/
def alpha12 : Fin 15 → ℚ := fun i => if i.val = 2 then 40 / 77 else if i.val = 10 then -26 / 77 else 0

def central12 : ℕ × ℕ → ℚ := synth (translate (n := 15) S12 5) image12 alpha12

/-- Theorem 13 of the 2019 paper as printed (read at `λ0 + u`) returns `-37/77`, the erratum's version (read at
`λδ + u`) returns `-3/77`; the two-pixel decoder returns all fifteen coefficients. -/
theorem demo12 :
    central12 (shifted (0, 0) 5 (2 : Fin 15)) - round (central12 (shifted (0, 0) 5 (2 : Fin 15))) = -37 / 77 ∧
    central12 (shifted (24, 23) 5 (2 : Fin 15)) - round (central12 (shifted (24, 23) 5 (2 : Fin 15))) = -3 / 77 ∧
    decodeCoeffs (translate (n := 15) S12 5) (shifted (0, 0) 5) (shifted (24, 23) 5) central12 = alpha12 := by
  decide +kernel

end XrayMath.Rounding
