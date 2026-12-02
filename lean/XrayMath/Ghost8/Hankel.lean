import XrayMath.Ghost8.Balance
import XrayMath.Ghost8.Eighth
import XrayMath.Ghost8.Residues

namespace XrayMath.Ghost8
open Ghost (pairing Direction)
open Polynomial
noncomputable section

private def cls (x y : F₃) : Fin 4 :=
  if x = 0 then 3 else if y = 0 then 0 else if y = x then 1 else 2

private def scale (x y : F₃) := if x = 0 then y else x
private def ca : Fin 4 → F₃ := ![1,1,1,0]
private def cb : Fin 4 → F₃ := ![0,1,2,1]

private theorem classify : ∀ x y : F₃, ¬ (x = 0 ∧ y = 0) →
    scale x y ≠ 0 ∧ scale x y * ca (cls x y) = x ∧ scale x y * cb (cls x y) = y ∧
    (cls x y = 0 ↔ y = 0) ∧ (cls x y = 1 ↔ x-y = 0) ∧
    (cls x y = 2 ↔ x+y = 0) ∧ (cls x y = 3 ↔ x = 0) := by decide

private def productZ (D : EightDirections) : ℤ[X] := ∏ i, (C (D i).1 * X + C (D i).2)

private theorem product_cast (D : EightDirections) (R : Type*) [CommRing R] :
    (productZ D).map (Int.castRingHom R) = ∏ i, (C ((D i).1 : R) * X + C ((D i).2 : R)) := by
  simp [productZ, Polynomial.map_prod]

private theorem balanced_product {D : EightDirections} (hb : Balanced D) :
    ∃ a b c d : ℕ, a ≤ 4 ∧ b ≤ 4 ∧ c ≤ 4 ∧ d ≤ 4 ∧ a+b+c+d = 8 ∧
    ∃ u : F₃, u ≠ 0 ∧ (productZ D).map (Int.castRingHom F₃) =
      C u * (X^a * (X+1)^b * (X+C 2)^c) := by
  obtain ⟨hn,hx,hy,hp,hm⟩ := hb
  let x (i : Fin 8) : F₃ := (D i).1
  let y (i : Fin 8) : F₃ := (D i).2
  let k (i : Fin 8) := cls (x i) (y i)
  let u (i : Fin 8) := scale (x i) (y i)
  let count (j : Fin 4) := (Finset.univ.filter (fun i => k i = j)).card
  have zero (t : ℤ) : (t : F₃) = 0 ↔ t % 3 = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
    rfl
  have cl (i : Fin 8) := classify (x i) (y i) (by
    rintro ⟨h₁,h₂⟩
    exact hn i ⟨(zero _).mp h₁,(zero _).mp h₂⟩)
  refine ⟨count 0,count 1,count 2,count 3,?_,?_,?_,?_,?_,∏ i,u i,
    Finset.prod_ne_zero_iff.mpr (fun i _ => (cl i).1),?_⟩
  · simpa only [count,k,(cl _).2.2.2.1,y,zero,classCount] using hy
  · simpa only [count,k,(cl _).2.2.2.2.1,x,y,← Int.cast_sub,zero,classCount] using hm
  · simpa only [count,k,(cl _).2.2.2.2.2.1,x,y,← Int.cast_add,zero,classCount] using hp
  · simpa only [count,k,(cl _).2.2.2.2.2.2,x,zero,classCount] using hx
  · have h := Finset.sum_fiberwise' (Finset.univ : Finset (Fin 8)) k (fun _ => (1 : ℕ))
    simpa [count,Fin.sum_univ_four,add_assoc] using h
  · let fac (j : Fin 4) : F₃[X] := C (ca j) * X + C (cb j)
    have eqn (i : Fin 8) : C (x i)*X+C (y i) = C (u i)*fac (k i) := by
      simp only [fac,mul_add,← mul_assoc,← map_mul]
      rw [(cl i).2.1,(cl i).2.2.1]
    rw [product_cast]
    change ∏ i, (C (x i)*X+C (y i)) = _
    simp_rw [eqn]
    rw [Finset.prod_mul_distrib, ← map_prod]
    apply congrArg (C (∏ i,u i) * ·)
    rw [← Finset.prod_fiberwise' Finset.univ k fac]
    simp only [Finset.prod_const]
    change ∏ j, fac j ^ count j = _
    rw [Fin.prod_univ_four]
    simp [fac,ca,cb]

private def scaled (D : EightDirections) (r : ℕ) : ℤ :=
  ((280 / Nat.choose 8 r : ℕ) : ℤ) * (productZ D).coeff r

private theorem scaled_rat (D : EightDirections) (r : ℕ) (hr : r ≤ 8) :
    (scaled D r : ℚ) = 280 * normalizedCoeff D r := by
  have hp := congrArg (fun p : ℚ[X] => p.coeff r) (product_cast D ℚ)
  simp only [coeff_map, Int.coe_castRingHom] at hp
  have he (i : Fin 8) : pairing (D i) (X : ℚ[X]) 1 =
      C ((D i).1 : ℚ) * X + C ((D i).2 : ℚ) := by simp [pairing]
  unfold normalizedCoeff scaled
  simp only [Int.cast_mul, he, ← hp]
  interval_cases r <;> norm_num [Nat.choose] <;> ring

def middleProduct (D : EightDirections) : Matrix (Fin 5) (Fin 5) ℚ :=
  fun i j => normalizedCoeff D (i.val+j.val)

theorem balanced_ranks {D : EightDirections} (hb : Balanced D) :
    HankelFull D ∧ 4 ≤ (middleProduct D).rank := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,sum,u,hu,hp⟩ := balanced_product hb
  have mod3 (r : ℕ) : (scaled D r : F₃) = u * entries a b c r := by
    have e := congrArg (fun p : F₃[X] => p.coeff r) hp
    simp only [coeff_map,Int.coe_castRingHom,coeff_C_mul] at e
    simp only [scaled,Int.cast_mul,Int.cast_natCast,e,entries_spec]
    ring
  have lift_minor (r s : Fin 4 → ℕ) (bound : ∀ i j, r i + s j ≤ 8)
      (hn : (Matrix.det (Matrix.of fun i j => entries a b c (r i+s j))) ≠ 0) :
      (Matrix.det (Matrix.of fun i j => normalizedCoeff D (r i+s j))) ≠ 0 := by
    let A : Matrix (Fin 4) (Fin 4) ℤ := fun i j => scaled D (r i+s j)
    have hz : A.det ≠ 0 := by
      intro h
      have e := Int.cast_det (R := F₃) A
      rw [h,Int.cast_zero] at e
      have eqn : A.map (fun z : ℤ => (z : F₃)) = u • Matrix.of (fun i j => entries a b c (r i+s j)) :=
        Matrix.ext fun i j => mod3 _
      rw [eqn, Matrix.det_smul] at e
      exact (mul_ne_zero (pow_ne_zero _ hu) hn) e.symm
    have e := Int.cast_det (R := ℚ) A
    have eqn : A.map (fun z : ℤ => (z : ℚ)) = (280 : ℚ) • Matrix.of (fun i j => normalizedCoeff D (r i+s j)) :=
      Matrix.ext fun i j => scaled_rat D _ (bound i j)
    rw [eqn,Matrix.det_smul] at e
    intro h
    rw [show (Matrix.of (fun i j => normalizedCoeff D (r i+s j))).det = 0 from h,mul_zero] at e
    exact hz (by exact_mod_cast e)
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := residue_minors ha hb hc hd sum
  constructor
  · intro v hv
    have hn := lift_minor (fun i => (r i).val) Fin.val (by intros; omega) hr
    apply Matrix.mulVec_injective_of_det_ne_zero hn
    rw [Matrix.mulVec_zero]
    ext i
    simpa [Matrix.mulVec,dotProduct,mul_comm] using hv (r i)
  · have hn := lift_minor (fun i => (s i).val) (fun i => (s i).val) (by intros; omega) hs
    have he := Matrix.rank_of_det_ne_zero (A := (middleProduct D).submatrix s s) hn
    simpa [he] using Matrix.rank_submatrix_le (middleProduct D) s s

#print axioms balanced_ranks
end
end XrayMath.Ghost8
