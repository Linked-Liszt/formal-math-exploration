import XrayMath.GhostGeneral.Statement

namespace XrayMath.GhostGeneral
open Module LinearMap Submodule
noncomputable section

variable {N : ℕ} (p : Fin N → ℚ × ℚ) (w : Fin N → ℚ)

private def mon (a b : ℕ) : Fin N → ℚ := fun s => (p s).1^a * (p s).2^b

/-- Restrictions of polynomials of degree strictly less than t. -/
private def filtration (t : ℕ) : Submodule ℚ (Fin N → ℚ) :=
  span ℚ {v | ∃ a b, a+b < t ∧ mon p a b = v}

private theorem mon_mem {a b t} (h : a+b < t) : mon p a b ∈ filtration p t :=
  subset_span ⟨a,b,h,rfl⟩

private def test (e : ℕ) : (Fin N → ℚ) →ₗ[ℚ] (Fin (e+1) → ℚ) :=
  (Matrix.of fun (i : Fin (e+1)) s => w s * mon p i (e-i) s).mulVecLin

private theorem test_mon (e a b : ℕ) (i : Fin (e+1)) :
    test p w e (mon p a b) i = mixed p w (i+a) (e-i+b) := by
  simp only [test, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    mon, mixed, pow_add]
  apply Finset.sum_congr rfl
  intro s _
  ring

private theorem increment {k d : ℕ} (hd : d ≤ k)
    (low : ∀ a b, a+b < k → mixed p w a b = 0) :
    (hankel (fun i => mixed p w i (k-i)) k d).rank + finrank ℚ (filtration p d) ≤
      finrank ℚ (filtration p (d+1)) := by
  let L := (test p w (k-d)).domRestrict (filtration p (d+1))
  let H := hankel (fun i => mixed p w i (k-i)) k d
  have hr : span ℚ (Set.range H.col) ≤ L.range := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨⟨mon p j (d-j), mon_mem p (by omega)⟩, ?_⟩
    ext i
    change test p w (k-d) (mon p j (d-j)) i = mixed p w (i+j) (k-(i+j))
    rw [test_mon]
    congr 1
    omega
  have inc : filtration p d ≤ filtration p (d+1) := by
    apply span_le.mpr
    rintro _ ⟨a,b,h,rfl⟩
    exact mon_mem p (by omega)
  have killed : filtration p d ≤ (test p w (k-d)).ker := by
    apply span_le.mpr
    rintro _ ⟨a,b,h,rfl⟩
    ext i
    rw [test_mon]
    exact low _ _ (by omega)
  let f := inclusion inc
  have hf : f.range ≤ L.ker := by
    rintro _ ⟨v,rfl⟩
    exact killed v.property
  have h₁ := Submodule.finrank_mono hr
  have h₂ := Submodule.finrank_mono hf
  rw [Matrix.finrank_span_range_col] at h₁
  rw [LinearMap.finrank_range_of_inj (inclusion_injective inc)] at h₂
  exact (Nat.add_le_add h₁ h₂).trans_eq L.finrank_range_add_finrank_ker

theorem length_proved : LengthTarget := by
  intro N k p w low
  have bound (t : ℕ) (ht : t ≤ k+1) :
      ∑ d ∈ Finset.range t, (hankel (fun i => mixed p w i (k-i)) k d).rank ≤
        finrank ℚ (filtration p t) := by
    induction t with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, add_comm]
      exact (Nat.add_le_add_left (ih (by omega)) _).trans (increment p w (by omega) low)
  exact (bound _ le_rfl).trans ((filtration p (k+1)).finrank_le.trans_eq (by simp))

#print axioms length_proved
end
end XrayMath.GhostGeneral
