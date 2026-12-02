import XrayMath.GhostGeneral.Substitution

namespace XrayMath.GhostGeneral
open Polynomial Matrix
noncomputable section

private def evaluate {N : ℕ} (p : Fin N → ℚ × ℚ) (e : ℕ) : Matrix (Fin (e+1)) (Fin N) ℚ :=
  of fun i s => (p s).1 ^ i.val * (p s).2 ^ (e-i.val)

private theorem gram {N : ℕ} (p : Fin N → ℚ × ℚ) (w : Fin N → ℚ) {k d : ℕ} (hd : d ≤ k) :
    hankel (divided (powerForm p w k) k) k d =
      evaluate p (k-d) * diagonal w * (evaluate p d).transpose := by
  ext i j
  change divided _ k (i.val+j.val) = _
  rw [divided_powerForm _ _ _ _ (by omega),Matrix.mul_apply]
  simp only [mul_diagonal,transpose_apply,evaluate,of_apply,mixed]
  apply Finset.sum_congr rfl
  intro s _
  rw [show k-(i.val+j.val) = (k-d-i.val)+(d-j.val) by omega,pow_add,pow_add]
  ring

private def transformMon (T : Change) (e : ℕ) (j : Fin (e+1)) :=
  (factor (T.a,T.b))^j.val * (factor (T.c,T.d))^(e-j.val)

private def transformMatrix (T : Change) (e : ℕ) : Matrix (Fin (e+1)) (Fin (e+1)) ℚ :=
  of fun i j => (transformMon T e i).coeff j

private theorem evaluate_change {N : ℕ} (T : Change) (p : Fin N → ℚ × ℚ) (e : ℕ) :
    evaluate (T.act ∘ p) e = transformMatrix T e * evaluate p e := by
  ext i s
  have deg (v : ℚ × ℚ) (j : ℕ) : ((factor v)^j).natDegree ≤ j := by
    rw [natDegree_pow]; simpa [factor] using Nat.mul_le_mul_left j (natDegree_linear_le (a:=v.1) (b:=v.2))
  have eq := homEval_sum (transformMon T e i) (k:=e)
    (natDegree_mul_le.trans ((Nat.add_le_add (deg _ _) (deg _ _)).trans (by omega)))
    (p s).1 (p s).2
  have val : homEval (transformMon T e i) e (p s).1 (p s).2 =
      ((T.act (p s)).1)^i.val * ((T.act (p s)).2)^(e-i.val) := by
    unfold transformMon homEval
    conv_lhs => arg 2; arg 2; rw [show e = i.val+(e-i.val) by omega]
    rw [homogenize_mul _ _ (deg ..) (deg ..),map_mul]
    exact (congrArg₂ (· * ·) (homEval_power (T.a,T.b) i.val (p s).1 (p s).2)
      (homEval_power (T.c,T.d) (e-i.val) (p s).1 (p s).2))
  simp only [Matrix.mul_apply,transformMatrix,evaluate,of_apply,Function.comp_apply]
  simpa [mul_assoc] using val.symm.trans eq

/-- The inequality needed for transporting lower bounds. Applying this also
to the inverse gives equality for invertible substitutions. -/
theorem rank_subst_le (T : Change) {A : ℚ[X]} {k d : ℕ} (ha : A.natDegree ≤ k) (hd : d ≤ k) :
    (hankel (divided (T.subst k A) k) k d).rank ≤ (hankel (divided A k) k d).rank := by
  obtain ⟨p,w,rfl⟩ := exists_powerForm ha
  rw [Change.powerForm,gram _ _ hd,gram _ _ hd,evaluate_change,evaluate_change,transpose_mul]
  calc
    _ = ((transformMatrix T (k-d) * (evaluate p (k-d) * diagonal w * (evaluate p d).transpose)) *
      (transformMatrix T d).transpose).rank := by simp [Matrix.mul_assoc]
    _ ≤ _ := (rank_mul_le_left ..).trans (rank_mul_le_right ..)

def Change.delta (T : Change) := T.a*T.d-T.b*T.c

theorem subst_ne_zero (T : Change) {A : ℚ[X]} {k : ℕ} (hd : A.natDegree ≤ k)
    (hn : A ≠ 0) (ht : T.delta ≠ 0) : T.subst k A ≠ 0 := by
  let I : Change := ⟨T.d/T.delta,-T.b/T.delta,-T.c/T.delta,T.a/T.delta⟩
  have inverse (p : ℚ × ℚ) : I.act (T.act p) = p := by
    ext <;> dsimp [I,Change.act] <;> field_simp [ht] <;> unfold Change.delta <;> ring
  obtain ⟨p,w,eq⟩ := exists_powerForm hd
  intro he
  have back := congrArg (I.subst k) he
  rw [eq,Change.powerForm,Change.powerForm] at back
  have idp : I.act ∘ T.act ∘ p = p := funext fun i => inverse (p i)
  rw [idp,← eq] at back
  exact hn (by simpa [Change.subst,homEval] using back)

#print axioms rank_subst_le
end
end XrayMath.GhostGeneral
