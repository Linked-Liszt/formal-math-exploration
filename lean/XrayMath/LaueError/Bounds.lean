import XrayMath.LaueError.Statement

namespace XrayMath.LaueError
noncomputable section

private structure Form where
  val : Mat → Mat → ℝ
  symm : ∀ X Y, val X Y = val Y X
  mix : ∀ X Y Z (t : ℝ), val (X + t • Y) Z = val X Z + t * val Y Z
  pos : ∀ X, 0 ≤ val X X

private def F : Form where
  val := frob
  symm X Y := by simp only [frob, mul_comm]
  mix X Y Z t := by simp [frob, Fin.sum_univ_succ]; ring
  pos X := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

variable {k : ℕ} {d : Spots k}

private theorem block_mix (X Y : Mat) (t : ℝ) (i : Fin k) (j : I) :
    block d (X+t • Y) i j = block d X i j + t * block d Y i j := by
  simp [block, Matrix.add_mulVec, Matrix.smul_mulVec, Fin.sum_univ_succ]
  ring

private def G (hw : ∀ i, 0 ≤ d.w i) : Form where
  val := gram d
  symm X Y := by unfold gram; congr 1; funext i; congr 1; apply Finset.sum_congr rfl; intros; ring
  mix X Y Z t := by
    unfold gram
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [block_mix, Fin.sum_univ_succ]
    ring
  pos X := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hw i) (Finset.sum_nonneg fun j _ => mul_self_nonneg _)

private theorem Form.quad (q : Form) (X Y : Mat) (t : ℝ) :
    q.val (X+t • Y) (X+t • Y) = q.val X X + 2*t*q.val X Y + t^2*q.val Y Y := by
  rw [q.mix, q.symm X (_+_), q.mix, q.symm Y (_+_), q.mix, q.symm Y X]
  ring

private theorem Form.cs (q : Form) (X Y : Mat) :
    |q.val X Y| ≤ √(q.val X X) * √(q.val Y Y) := by
  have h := discrim_le_zero (a := q.val Y Y) (b := 2*q.val X Y) (c := q.val X X)
    (fun t => by linarith only [q.quad X Y t, q.pos (X+t • Y)])
  rw [discrim] at h
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (q.pos X), Real.sq_sqrt (q.pos Y)]
  nlinarith

private theorem input_bound (A : Mat) (h : Vec) :
    sqLen (A.mulVec h) ≤ frob A A * sqLen h := by
  unfold sqLen frob
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  simpa [Matrix.mulVec, dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) h

private theorem angular_budget (hw : ∀ i, 0 ≤ d.w i) {A θ} (ha : frob A A = 1)
    (hθ : Angular d A θ) : √(gram d A A) ≤ budget d θ := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  have hi := input_bound A (d.h i)
  rw [ha, one_mul] at hi
  simpa [sqLen, sq] using (hθ i).trans (mul_le_mul_of_nonneg_right hi (sq_nonneg _))

theorem orthogonal_part {A B : Mat} (ha : frob A A = 1) (hb : frob B B = 1) :
    let c := frob A B
    let Y := A + (-c) • B
    frob Y B = 0 ∧ frob Y Y = 1-c^2 ∧ |c| ≤ 1 := by
  dsimp only
  have h₁ := F.mix A B B (-(frob A B))
  have h₂ := F.quad A B (-(frob A B))
  have h₃ := F.cs A B
  change frob _ _ = _ at h₁ h₂
  change |frob A B| ≤ √(frob A A) * √(frob B B) at h₃
  rw [ha,hb,Real.sqrt_one,one_mul] at h₃
  exact ⟨by simpa [F,hb] using h₁, by rw [h₂]; simp [F, ha,hb]; ring, h₃⟩

private theorem from_gap {A B : Mat} {s u : ℝ} (hs : 0 < s)
    (bound : s^2*(1-(frob A B)^2) ≤ u^2) (hu : 0 ≤ u) :
    lineSin A B ≤ u/s := by
  apply (le_div_iff₀ hs).2
  unfold lineSin
  by_cases h : 0 ≤ 1 - frob A B ^ 2
  · apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hs.le) hu).mp
    rw [mul_pow, Real.sq_sqrt h, mul_comm]
    exact bound
  · simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h),hu]

theorem frob_cs (X Y : Mat) : |frob X Y| ≤ √(frob X X) * √(frob Y Y) := F.cs X Y

theorem frob_nonneg (X : Mat) : 0 ≤ frob X X := F.pos X

theorem frob_mix (X Y Z : Mat) (t : ℝ) :
    frob (X+t • Y) Z = frob X Z + t*frob Y Z := F.mix X Y Z t

theorem perturbation : PerturbationTarget := by
  intro k d A B θ s hw ha hb hθ hs hg
  let c := frob A B
  let Y := A + (-c) • B
  obtain ⟨ho,hy,hc⟩ := orthogonal_part ha hb
  have low := hg Y ho
  rw [show frob Y Y = _ from hy] at low
  let q := G hw
  let a := √(gram d A A)
  let b := √(gram d B B)
  have aa : a^2 = gram d A A := Real.sq_sqrt (q.pos A)
  have bb : b^2 = gram d B B := Real.sq_sqrt (q.pos B)
  have cross : |c * gram d A B| ≤ a*b := by
    rw [abs_mul]
    simpa [a,b,c,q,G] using mul_le_mul hc (q.cs A B) (abs_nonneg _) zero_le_one
  have csq : c^2 ≤ 1 := by simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg c) zero_le_one).2 hc
  have small := mul_le_mul_of_nonneg_right csq (q.pos B)
  have ex : gram d Y Y = _ := q.quad A B (-c)
  change gram d Y Y = gram d A A + 2 * -c * gram d A B + (-c)^2 * gram d B B at ex
  have e : lineSin A B ≤ (a+b)/s := by
    apply from_gap hs _ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    change s^2*(1-c^2) ≤ _ at low ⊢
    change c^2 * gram d B B ≤ 1 * gram d B B at small
    nlinarith only [low,ex,small,aa,bb,(abs_le.mp cross).1]
  exact e.trans (div_le_div_of_nonneg_right (add_le_add_left (angular_budget hw ha hθ) _) hs.le)

private theorem Form.scale (q : Form) (X : Mat) (t : ℝ) :
    q.val (t • X) (t • X) = t^2*q.val X X := by
  have zeroVal (Z : Mat) : q.val 0 Z = 0 := by
    have h := q.mix 0 X Z 1
    simp at h
    linarith
  simpa [zeroVal] using q.quad 0 X t

private theorem min_homogeneous (hw : ∀ i, 0 ≤ d.w i) {B : Mat}
    (hm : ∀ X, frob X X = 1 → gram d B B ≤ gram d X X)
    (X : Mat) (hx : 0 < frob X X) : gram d B B * frob X X ≤ gram d X X := by
  let t := (√(frob X X))⁻¹
  have ht : t^2 * frob X X = 1 := by
    dsimp [t]
    rw [inv_pow,Real.sq_sqrt hx.le, inv_mul_cancel₀ hx.ne']
  have hf : frob (t • X) (t • X) = 1 := (F.scale X t).trans ht
  have h := hm _ hf
  rw [show gram d (t • X) (t • X) = t^2*gram d X X from (G hw).scale X t] at h
  have h' := mul_le_mul_of_nonneg_right h hx.le
  calc
    _ ≤ _ := h'
    _ = gram d X X := by linear_combination (gram d X X) * ht

theorem minimum : MinimumTarget := by
  intro k d A B θ s hw ha hb hθ hs hg hm
  let c := frob A B
  let Y := A + (-c) • B
  obtain ⟨ho,hy,_⟩ := orthogonal_part ha hb
  have hy' : frob Y B = 0 := ho
  have hz : frob B Y = 0 := (F.symm B Y).trans hy'
  have orth : gram d B Y = 0 := by
    have pol (t : ℝ) : 0 ≤ (gram d Y Y - gram d B B * frob Y Y) * (t*t) +
        (2*gram d B Y)*t + 0 := by
      have hf := F.quad B Y t
      change frob _ _ = frob B B + 2*t*frob B Y + t^2*frob Y Y at hf
      rw [hb,hz] at hf
      have hpos : 0 < frob (B+t • Y) (B+t • Y) := by
        rw [hf]; nlinarith only [mul_nonneg (sq_nonneg t) (show 0 ≤ frob Y Y from F.pos Y)]
      have h := min_homogeneous hw hm _ hpos
      rw [hf, show gram d (B+t • Y) (B+t • Y) = _ from (G hw).quad B Y t] at h
      change gram d B B * _ ≤ gram d B B + 2*t*gram d B Y + t^2*gram d Y Y at h
      linarith only [h]
    have disc := discrim_le_zero pol
    rw [discrim] at disc
    nlinarith
  have rev : Y+c • B = A := by simp [Y,neg_smul,add_assoc]
  have ex := (G hw).quad Y B c
  change gram d _ _ = gram d Y Y + 2*c*gram d Y B + c^2*gram d B B at ex
  rw [rev, show gram d Y B = 0 from ((G hw).symm Y B).trans orth] at ex
  have low := hg Y ho
  rw [show frob Y Y = _ from hy] at low
  have ha' : 0 ≤ gram d A A := (G hw).pos A
  have e : lineSin A B ≤ √(gram d A A)/s := by
    apply from_gap hs _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt ha']
    nlinarith only [ex,low,mul_nonneg (sq_nonneg c) (show 0 ≤ gram d B B from (G hw).pos B)]
  exact e.trans (div_le_div_of_nonneg_right (angular_budget hw ha hθ) hs.le)

theorem certificate_sound : CertificateTarget := by
  intro k m d B s p forms hp hid X hx
  have h := hid X hx
  linarith only [h, Finset.sum_nonneg (s := Finset.univ)
    (fun j _ => mul_nonneg (hp j) (sq_nonneg (forms j X)))]

private theorem Form.expand {m : ℕ} (q : Form) (E : Fin m → Mat) (x : Fin m → ℝ)
    (Z : Mat) (S : Finset (Fin m)) :
    q.val (∑ i ∈ S, x i • E i) Z = ∑ i ∈ S, x i * q.val (E i) Z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h := q.mix 0 Z Z 1
    simp at h ⊢
    linarith
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    rw [add_comm (x j • _), q.mix, ih, add_comm]

private theorem Form.coordinates {m : ℕ} (q : Form) (E : Fin m → Mat) (x : Fin m → ℝ) :
    let X := ∑ i, x i • E i
    q.val X X = ∑ i, x i * ∑ j, q.val (E i) (E j) * x j := by
  dsimp only
  rw [q.expand]
  apply Finset.sum_congr rfl
  intro i _
  rw [q.symm, q.expand]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [q.symm, mul_comm]

/-- Finite matrix version: supply spanning complement columns and check the
restricted Gram difference entry by entry against L diag(p) Lᵀ. -/
theorem ldl_sound {m : ℕ} (d : Spots k) (B : Mat) (s : ℝ)
    (hw : ∀ i, 0 ≤ d.w i) (E : Fin m → Mat)
    (span : ∀ X, frob X B = 0 → ∃ x : Fin m → ℝ, X = ∑ i, x i • E i)
    (L : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i)
    (entries : ∀ i j, gram d (E i) (E j) - s^2 * frob (E i) (E j) =
      (L * Matrix.diagonal p * L.transpose) i j) : gap d B s := by
  intro X hX
  obtain ⟨x,rfl⟩ := span X hX
  let M := L * Matrix.diagonal p * L.transpose
  have psd : M.PosSemidef := by
    simpa [M,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.diagonal hp).mul_mul_conjTranspose_same L
  have pos := psd.dotProduct_mulVec_nonneg x
  change 0 ≤ ∑ i, (star x) i * ∑ j, M i j * x j at pos
  simp only [Pi.star_apply,star_trivial] at pos
  have eqn : gram d (∑ i, x i • E i) (∑ i, x i • E i) -
      s^2*frob (∑ i, x i • E i) (∑ i, x i • E i) = ∑ i, x i * ∑ j, M i j*x j := by
    rw [show gram d _ _ = _ from (G hw).coordinates E x,
      show frob _ _ = _ from F.coordinates E x,Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change x i * (∑ j, gram d (E i) (E j) * x j) -
      s^2*(x i * (∑ j, frob (E i) (E j) * x j)) = _
    rw [mul_left_comm, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show M i j = _ from (entries i j).symm]
    ring
  linarith only [eqn,pos]

end
end XrayMath.LaueError
