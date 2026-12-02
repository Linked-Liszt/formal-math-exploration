import XrayMath.LaueError.Bounds

namespace XrayMath.LaueError
noncomputable section

-- Rational LDLᵀ witnesses, in row-major order with X₂₂ eliminated by trace zero.
-- The final ring identity ties every coefficient to the original projector blocks.

theorem spread : SpreadTarget := by
  let p : Fin 8 → ℝ := ![13/6, 23/36, 23/36, 91/276, 13/8, 23/36, 91/276, 91/276]
  let f : Fin 8 → Mat → ℝ := ![fun X => (1) * X 0 0 + (1/2) * X 1 1,
    fun X => (1) * X 0 1 + (-16/23) * X 1 0,
    fun X => (1) * X 0 2 + (-16/23) * X 2 0,
    fun X => (1) * X 1 0,
    fun X => (1) * X 1 1,
    fun X => (1) * X 1 2 + (-16/23) * X 2 1,
    fun X => (1) * X 2 0,
    fun X => (1) * X 2 1]
  apply certificate_sound (frame 1) (1 : Mat) (1/2) p f
  · intro j; fin_cases j <;> norm_num [p]
  · intro X hX
    have ht : X 2 2 = -(X 0 0 + X 1 1) := by
      norm_num [frob, Fin.sum_univ_succ, Matrix.one_apply] at hX
      linarith
    norm_num [gram, block, frame, sqLen, Matrix.mulVec, dotProduct,
      frob, Fin.sum_univ_succ, p, f, ht]
    ring

theorem near_zone : NearZoneTarget := by
  let p : Fin 8 → ℝ := ![2786533/2693400, 16119599/16160400, 121199/16160400, 19111800601/1296015759600, 23415826867/149358168800, 121199/16160400, 19143639001/9744399600, 19143639001/9744399600]
  let f : Fin 8 → Mat → ℝ := ![fun X => (1) * X 0 0 + (-5133467/5573066) * X 1 1,
    fun X => (1) * X 0 1 + (-16000000/16119599) * X 1 0,
    fun X => (1) * X 0 2 + (-160000/121199) * X 2 0,
    fun X => (1) * X 1 0,
    fun X => (1) * X 1 1,
    fun X => (1) * X 1 2 + (-160000/121199) * X 2 1,
    fun X => (1) * X 2 0,
    fun X => (1) * X 2 1]
  apply certificate_sound (frame 10) (1 : Mat) (1/20) p f
  · intro j; fin_cases j <;> norm_num [p]
  · intro X hX
    have ht : X 2 2 = -(X 0 0 + X 1 1) := by
      norm_num [frob, Fin.sum_univ_succ, Matrix.one_apply] at hX
      linarith
    norm_num [gram, block, frame, sqLen, Matrix.mulVec, dotProduct,
      frob, Fin.sum_univ_succ, p, f, ht]
    ring
end
end XrayMath.LaueError
