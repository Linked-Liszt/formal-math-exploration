import XrayMath.Ghost.Seventh

namespace XrayMath.Ghost
noncomputable section
open Polynomial

def Balanced (D : SevenDirections) : Prop :=
  (Finset.univ.filter (fun i => ((D i).2 : ZMod 2) = 0)).card = 3 ∧
  ∀ i, ((D i).2 : ZMod 2) = 0 → ((D i).1 : ZMod 2) = 1

private def productZ (D : SevenDirections) : ℤ[X] :=
  ∏ i, (C (D i).1 * X + C (D i).2)

private theorem product_cast (D : SevenDirections) (R : Type*) [CommRing R] :
    (productZ D).map (Int.castRingHom R) = ∏ i, (C ((D i).1 : R) * X + C ((D i).2 : R)) := by
  simp [productZ, Polynomial.map_prod]

private theorem parity (D : SevenDirections) (hb : Balanced D) :
    ∃ Q : (ZMod 2)[X], (productZ D).map (Int.castRingHom _) = X^3 * Q ∧ Q.coeff 0 = 1 := by
  let P (i : Fin 7) : (ZMod 2)[X] := C ((D i).1 : ZMod 2) * X + C ((D i).2 : ZMod 2)
  let even (i : Fin 7) := ((D i).2 : ZMod 2) = 0
  let A := Finset.univ.filter even
  let B := Finset.univ.filter (fun i => ¬ even i)
  refine ⟨∏ i ∈ B, P i, ?_, ?_⟩
  · rw [product_cast]
    change ∏ i, P i = _
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ even P]
    congr 1
    calc
      ∏ i ∈ A, P i = ∏ _i ∈ A, X := Finset.prod_congr rfl fun i hi => by
        have h := (Finset.mem_filter.mp hi).2
        simp only [P, hb.2 i h, show ((D i).2 : ZMod 2) = 0 from h, map_one, map_zero, one_mul, add_zero]
      _ = _ := by rw [Finset.prod_const, show A.card = 3 from hb.1]
  · rw [coeff_zero_eq_eval_zero, eval_prod]
    apply Finset.prod_eq_one
    intro i hi
    have h : ((D i).2 : ZMod 2) ≠ 0 := (Finset.mem_filter.mp hi).2
    have one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    simp [P, one _ h]

private def scaled (D : SevenDirections) (r : ℕ) : ℤ :=
  (105 / (Nat.choose 7 r : ℤ)) * (productZ D).coeff r

private theorem scaled_rat (D : SevenDirections) (r : ℕ) (hr : r ≤ 7) :
    (scaled D r : ℚ) = 105 * normalizedCoeff D r := by
  have hp := congrArg (fun p : ℚ[X] => p.coeff r) (product_cast D ℚ)
  simp only [coeff_map, Int.coe_castRingHom] at hp
  have he (i : Fin 7) : pairing (D i) (X : ℚ[X]) 1 =
      C ((D i).1 : ℚ) * X + C ((D i).2 : ℚ) := by simp [pairing]
  unfold normalizedCoeff scaled
  simp only [Int.cast_mul, he, ← hp]
  interval_cases r <;> norm_num [Nat.choose] <;> ring

private theorem parity_scaled {D : SevenDirections} (hb : Balanced D) (r : ℕ) (hr : r ≤ 3) :
    (scaled D r : ZMod 2) = if r = 3 then 1 else 0 := by
  obtain ⟨Q, hQ, hzero⟩ := parity D hb
  have hp := congrArg (fun p : (ZMod 2)[X] => p.coeff r) hQ
  simp only [coeff_map, Int.coe_castRingHom, coeff_X_pow_mul'] at hp
  unfold scaled
  rw [Int.cast_mul, hp]
  interval_cases r <;> norm_num [Nat.choose, hzero] <;> decide

private def H (D : SevenDirections) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => scaled D (i.val+j.val)

private theorem scaled_det {D : SevenDirections} (hb : Balanced D) : (H D).det ≠ 0 := by
  let A := (H D).map (fun x => (x : ZMod 2))
  have hij (i j : Fin 4) : A i j = (scaled D (i.val+j.val) : ZMod 2) := rfl
  have hinj : Function.Injective A.mulVec := by
    intro x y he
    have row (i : Fin 4) := congrFun he i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hij] at row
    have h3 := row 0
    norm_num [parity_scaled hb] at h3
    have h2 := row 1
    norm_num [parity_scaled hb, h3] at h2
    have h1 := row 2
    norm_num [parity_scaled hb, h3, h2] at h1
    have h0 := row 3
    norm_num [parity_scaled hb, h3, h2, h1] at h0
    exact funext fun i => by fin_cases i <;> assumption
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  intro hz
  have he : A.det = 0 := (Int.cast_det (R := ZMod 2) (H D)).symm.trans (by simp [hz])
  exact hd.ne_zero he

theorem hankel_of_balanced {D : SevenDirections} (hb : Balanced D) : HankelFull D := by
  intro c hc
  let A := (H D).map (fun x => (x : ℚ))
  have hd : A.det ≠ 0 := by
    rw [show A.det = ((H D).det : ℚ) from (Int.cast_det _).symm]
    exact_mod_cast scaled_det hb
  apply Matrix.mulVec_injective_of_det_ne_zero hd
  rw [Matrix.mulVec_zero]
  ext i
  have hrow := hc (i.castLE (by decide))
  change ∑ j : Fin 4, c j * normalizedCoeff D (i.val+j.val) = 0 at hrow
  change ∑ j : Fin 4, (scaled D (i.val+j.val) : ℚ) * c j = 0
  calc
    _ = 105 * ∑ j : Fin 4, c j * normalizedCoeff D (i.val+j.val) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [scaled_rat _ _ (by omega)]
      ring
    _ = 0 := by rw [hrow, mul_zero]

#print axioms hankel_of_balanced
end
end XrayMath.Ghost
