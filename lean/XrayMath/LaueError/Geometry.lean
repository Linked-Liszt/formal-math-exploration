import XrayMath.LaueError.Fixtures

namespace XrayMath.LaueError
noncomputable section

/-- Cosine-form unsigned line test, without normalization of the detector ray. -/
theorem angular_of_cosine {k} (d : Spots k) (A : Mat) (θ : Fin k → ℝ)
    (hq : ∀ i, 0 < sqLen (d.q i))
    (hc : ∀ i, sqLen (d.q i) * sqLen (A.mulVec (d.h i)) * (Real.cos (θ i))^2 ≤
      (∑ j, d.q i j * A.mulVec (d.h i) j)^2) : Angular d A θ := by
  intro i
  let v := A.mulVec (d.h i)
  let q := d.q i
  let b := ∑ j, q j * v j
  have hp : sqLen (block d A i) = sqLen v - b^2/sqLen q := by
    let t := b / sqLen q
    calc
      _ = sqLen v - 2*t*b + t^2*sqLen q := by
        change (∑ j, (v j - q j * b / sqLen q)^2) = _
        simp only [mul_div_assoc]
        change (∑ j, (v j - q j * t)^2) = _
        simp only [sqLen, b, Fin.sum_univ_succ]
        ring
      _ = _ := by dsimp only [t]; field_simp [(hq i).ne', show sqLen q ≠ 0 from (hq i).ne']; ring
  rw [hp]
  have h : sqLen q * sqLen v * (Real.cos (θ i))^2 ≤ b^2 := hc i
  have h' : sqLen v * (Real.cos (θ i))^2 ≤ b^2 / sqLen q :=
    (le_div_iff₀ (hq i)).2 (by linarith only [h])
  change _ ≤ sqLen v * _
  nlinarith only [h',congrArg (fun x : ℝ => sqLen v*x) (Real.sin_sq_add_cos_sq (θ i))]

private def unitId : Mat := (1 / √3 : ℝ) • (1 : Mat)

private theorem identity_unit : frob unitId unitId = 1 := by
  norm_num [unitId, frob, Fin.sum_univ_succ, Matrix.one_apply]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

private theorem transfer {k} (d : Spots k) (s : ℝ) (hg : gap d 1 s) :
    gap d unitId s := by
  intro X h
  apply hg X
  have h' : frob X unitId = frob X 1 * (1 / √3) := by
    simp [frob, unitId, Fin.sum_univ_succ, Matrix.one_apply]
    ring
  rw [h'] at h
  exact (mul_eq_zero.mp h).resolve_right (by positivity)

private theorem fixture_error (n s : ℝ) (A : Mat) (θ : ℝ) (ha : frob A A = 1)
    (hg : gap (frame n) 1 s) (hs : 0 < s)
    (hθ : Angular (frame n) A (fun _ => θ)) :
    lineSin A unitId ≤ 2*|Real.sin θ|/s := by
  have hd : 0 < 2*n^2+1 := by positivity
  have hw (i : Fin 4) : 0 ≤ (frame n).w i := by dsimp [frame]; positivity
  have e := perturbation (frame n) A unitId _ s hw ha identity_unit hθ hs (transfer _ _ hg)
  have normH (i : Fin 4) : sqLen ((frame n).h i) = 2*n^2+1 := by
    fin_cases i <;> simp [frame,sqLen,Fin.sum_univ_succ] <;> ring
  have proj (i : Fin 4) (j : I) : block (frame n) unitId i j = 0 := by
    unfold block
    change _ - _ * _ / sqLen ((frame n).h i) = 0
    rw [normH]
    fin_cases i <;> fin_cases j <;>
      simp [frame,unitId,Matrix.smul_mulVec,Fin.sum_univ_succ] <;> field_simp <;> ring
  have bz : gram (frame n) unitId unitId = 0 := by simp [gram,proj]
  have budgetEq : budget (frame n) (fun _ => θ) = 2*|Real.sin θ| := by
    unfold budget
    simp_rw [normH]
    change √(∑ _ : Fin 4, 1/(2*n^2+1)*((2*n^2+1)*(Real.sin θ)^2)) = _
    rw [show 1/(2*n^2+1)*((2*n^2+1)*(Real.sin θ)^2) = (Real.sin θ)^2 by field_simp]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
    norm_num
  simpa [bz,budgetEq] using e

/-- Error bars at a uniform angular tolerance, with identity fit normalized in ℝ⁹. -/
theorem fixture_bars (A : Mat) (θ : ℝ) (ha : frob A A = 1) :
    (Angular (frame 1) A (fun _ => θ) → lineSin A ((1/√3 : ℝ) • 1) ≤ 4*|Real.sin θ|) ∧
    (Angular (frame 10) A (fun _ => θ) → lineSin A ((1/√3 : ℝ) • 1) ≤ 40*|Real.sin θ|) := by
  constructor
  · intro h
    have e := fixture_error 1 (1/2) A θ ha spread (by norm_num) h
    change lineSin A unitId ≤ _
    linarith
  · intro h
    have e := fixture_error 10 (1/20) A θ ha near_zone (by norm_num) h
    change lineSin A unitId ≤ _
    linarith

end
end XrayMath.LaueError
