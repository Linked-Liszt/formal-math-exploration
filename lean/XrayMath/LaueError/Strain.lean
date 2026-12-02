import XrayMath.LaueError.StrainStatement
import XrayMath.LaueError.Bounds

namespace XrayMath.LaueError
noncomputable section

private theorem component_dot (C X : Mat) (i j : I) :
    strainComponent C X i j = frob X (sensitivity C i j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [strainComponent, sensitivity, frob, Matrix.mul_apply, Matrix.trace,
      Matrix.diag, Fin.sum_univ_succ] <;> ring

theorem component_error : ComponentTarget := by
  intro C A B i j δ ha hb hsign herr
  let c := frob A B
  let K := sensitivity C i j
  let Y := A + (-c) • B
  have hcs (X Z : Mat) : |frob X Z| ≤ √(frob X X)*√(frob Z Z) := frob_cs X Z
  have one : c ≤ 1 := by
    have h := hcs A B
    simpa [c,ha,hb,abs_of_nonneg hsign] using h
  have ysq : frob Y Y = 1-c^2 := (orthogonal_part ha hb).2.1
  have n : 0 ≤ 1-c^2 := ysq ▸ frob_nonneg Y
  have sn : (lineSin A B)^2 = 1-c^2 := Real.sq_sqrt n
  have s0 : 0 ≤ lineSin A B := Real.sqrt_nonneg _
  have d2 := (sq_le_sq₀ s0 (s0.trans herr)).2 herr
  have loss : 1-c ≤ δ^2 := by
    nlinarith only [sn, d2, mul_nonneg (show 0 ≤ c from hsign) (sub_nonneg.mpr one)]
  have ey := hcs Y K
  rw [ysq] at ey
  change |frob Y K| ≤ lineSin A B * √(frob K K) at ey
  have eb : |frob B K| ≤ √(frob K K) := by simpa [hb] using hcs B K
  have es : frob Y K = frob A K + (-c)*frob B K := frob_mix A B K (-c)
  rw [component_dot,component_dot]
  change |frob A K - frob B K| ≤ _
  calc
    _ = |frob Y K + (c-1)*frob B K| := by rw [es]; ring_nf
    _ ≤ |frob Y K| + |(c-1)*frob B K| := abs_add_le ..
    _ ≤ δ*√(frob K K) + δ^2*√(frob K K) := by
      rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr one)]
      apply add_le_add (ey.trans (mul_le_mul_of_nonneg_right herr (Real.sqrt_nonneg _)))
      exact mul_le_mul (by linarith only [loss]) eb (abs_nonneg _) (sq_nonneg _)
    _ = _ := by ring

end
end XrayMath.LaueError
