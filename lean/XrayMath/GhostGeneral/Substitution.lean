import XrayMath.GhostGeneral.Product

namespace XrayMath.GhostGeneral
open Polynomial
noncomputable section

def homEval {R : Type*} [CommRing R] [Algebra ℚ R] (A : ℚ[X]) (k : ℕ) (x y : R) : R :=
  MvPolynomial.aeval ![x,y] (A.homogenize k)

theorem homEval_sum {R : Type*} [CommRing R] [Algebra ℚ R] (A : ℚ[X]) {k : ℕ}
    (hd : A.natDegree ≤ k) (x y : R) :
    homEval A k x y = ∑ i : Fin (k+1), algebraMap ℚ R (A.coeff i) * x^i.val * y^(k-i.val) := by
  unfold homEval
  conv_lhs => rw [A.as_sum_range_C_mul_X_pow' (by omega : A.natDegree < k+1)]
  rw [homogenize_finsetSum,map_sum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  have le : i ≤ k := by omega
  simp [homogenize_X_pow le,mul_assoc]

theorem homEval_factor {R : Type*} [CommRing R] [Algebra ℚ R] (v : ℚ × ℚ) (x y : R) :
    homEval (factor v) 1 x y = algebraMap ℚ R v.1*x + algebraMap ℚ R v.2*y := by
  simp [homEval,factor,homogenize_X]

theorem homEval_power {R : Type*} [CommRing R] [Algebra ℚ R] (v : ℚ × ℚ) (k : ℕ) (x y : R) :
    homEval ((factor v)^k) k x y = (algebraMap ℚ R v.1*x + algebraMap ℚ R v.2*y)^k := by
  induction k with
  | zero => simp [homEval]
  | succ k ih =>
    have deg : ((factor v)^k).natDegree ≤ k := by rw [natDegree_pow]; simpa [factor] using Nat.mul_le_mul_left k (natDegree_linear_le (a:=v.1) (b:=v.2))
    rw [pow_succ,pow_succ,homEval,homogenize_mul _ _ deg (show (factor v).natDegree ≤ 1 from natDegree_linear_le),map_mul]
    exact congrArg₂ (· * ·) ih (homEval_factor ..)

structure Change where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

def Change.act (T : Change) (v : ℚ × ℚ) : ℚ × ℚ :=
  (T.a*v.1+T.b*v.2,T.c*v.1+T.d*v.2)

def Change.subst (T : Change) (k : ℕ) (A : ℚ[X]) :=
  homEval A k (factor (T.a,T.c)) (factor (T.b,T.d))

theorem Change.subst_factor (T : Change) (v : ℚ × ℚ) :
    T.subst 1 (factor v) = factor (T.act v) := by
  rw [Change.subst,homEval_factor]
  simp [Change.act,factor, map_add,map_mul]
  ring

theorem Change.subst_deg (T : Change) (k : ℕ) (A : ℚ[X]) (hd : A.natDegree ≤ k) :
    (T.subst k A).natDegree ≤ k := by
  rw [Change.subst,homEval_sum _ hd]
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add (natDegree_mul_le ..) le_rfl).trans
  simp only [Polynomial.algebraMap_apply,natDegree_C,zero_add,natDegree_pow]
  have h (i : ℕ) (v : ℚ × ℚ) : i*(factor v).natDegree ≤ i := by
    simpa [factor] using Nat.mul_le_mul_left i (natDegree_linear_le (a:=v.1) (b:=v.2))
  exact (Nat.add_le_add (h ..) (h ..)).trans (by omega)

def powerForm {N : ℕ} (p : Fin N → ℚ × ℚ) (w : Fin N → ℚ) (k : ℕ) : ℚ[X] :=
  ∑ s, C (w s) * (factor (p s))^k

theorem Change.powerForm (T : Change) {N : ℕ} (p : Fin N → ℚ × ℚ) (w : Fin N → ℚ) (k : ℕ) :
    T.subst k (powerForm p w k) = powerForm (T.act ∘ p) w k := by
  simp only [XrayMath.GhostGeneral.powerForm, Change.subst, homEval, homogenize_finsetSum,
    homogenize_C_mul,map_sum,map_mul,MvPolynomial.aeval_C]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  change homEval _ k _ _ = _
  rw [homEval_power]
  congr 1
  simpa [Change.subst,homEval_factor] using T.subst_factor (p i)

theorem coeff_powerForm {N : ℕ} (p : Fin N → ℚ × ℚ) (w : Fin N → ℚ) (k i : ℕ) :
    (powerForm p w k).coeff i = (k.choose i : ℚ) * mixed p w i (k-i) := by
  have single (x y : ℚ) : ((C x * X + C y)^k).coeff i = k.choose i * (x^i * y^(k-i)) := by
    rw [add_pow,finsetSum_coeff]
    simp only [mul_pow,← C_pow,← C_eq_natCast,coeff_mul_C,coeff_C_mul,coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; simp only [Finset.mem_range,not_lt] at h; simp [Nat.choose_eq_zero_of_lt (by omega : k < i)]
  simp only [powerForm,factor,finsetSum_coeff,coeff_C_mul,single,mixed,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem divided_powerForm {N : ℕ} (p : Fin N → ℚ × ℚ) (w : Fin N → ℚ) (k i : ℕ) (hi : i ≤ k) :
    divided (powerForm p w k) k i = mixed p w i (k-i) := by
  simp [divided,coeff_powerForm,show (k.choose i : ℚ) ≠ 0 from by exact_mod_cast Nat.choose_ne_zero hi]

theorem exists_powerForm {A : ℚ[X]} {k : ℕ} (hd : A.natDegree ≤ k) :
    ∃ (p : Fin (k+1) → ℚ × ℚ) (w : Fin (k+1) → ℚ), A = powerForm p w k := by
  let x (i : Fin (k+1)) := (i.val : ℚ)
  let M := (Matrix.vandermonde x).transpose
  have inj : Function.Injective x := by intro i j eq; apply Fin.ext; dsimp [x] at eq; exact_mod_cast eq
  have unit : IsUnit M := M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr
    (by simpa [M] using Matrix.det_vandermonde_ne_zero_iff.mpr inj))
  obtain ⟨w,hw⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr unit) (fun i => divided A k i.val)
  refine ⟨fun s => (x s,1),w,?_⟩
  ext i
  rw [coeff_powerForm]
  by_cases h : i ≤ k
  · have e := congrFun hw (⟨i,by omega⟩ : Fin (k+1))
    simp [M,Matrix.mulVec,dotProduct,Matrix.vandermonde_apply,divided] at e
    simp [mixed,mul_comm (w _)]; field_simp [Nat.choose_ne_zero h] at e
    linear_combination -e
  · simp [Nat.choose_eq_zero_of_lt (by omega : k < i),coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i)]

end
end XrayMath.GhostGeneral
