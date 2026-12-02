import XrayMath.Ghost8.Hyperbola

namespace XrayMath.Ghost.ChordChart
noncomputable section
open IntermediateField Polynomial
variable {I : Type*} [Fintype I] [Nonempty I] (S : ChordChart I ℚ)

private def extendScalars (K : Type*) [Field K] [Algebra ℚ K] : ChordChart I K where
  x p := algebraMap ℚ K (S.x p)
  y p := algebraMap ℚ K (S.y p)
  u i := algebraMap ℚ K (S.u i)
  v i := algebraMap ℚ K (S.v i)
  independent i j hij := by
    rw [← map_mul,← map_mul,← map_sub]
    exact (_root_.map_ne_zero _).mpr (S.independent i j hij)
  partner i p := by
    obtain ⟨q,t,ht,hx,hy⟩ := S.partner i p
    exact ⟨q,_,(_root_.map_ne_zero (algebraMap ℚ K)).mpr ht,by rw [hx,map_add,map_mul],
      by rw [hy,map_add,map_mul]⟩

private theorem not_difference_squares (size : Fintype.card I ≤ 22) (d k : ℚ) (hd : d ≠ 0)
    (h : ∀ p, S.x p ^ 2 - d*S.y p ^ 2 = k) : False := by
  let L := AlgebraicClosure ℚ
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ L d) (by decide : 0 < 2)
  let K := ℚ⟮z⟯
  let P : ℚ[X] := X^2-C d
  have mh : P.Monic := monic_X_pow_sub_C d (by decide)
  have he : aeval z P = 0 := by simp [P,hz]
  have hint : IsIntegral ℚ z := ⟨P,mh,he⟩
  let : FiniteDimensional ℚ K := adjoin.finiteDimensional hint
  have hdim : Module.finrank ℚ K ≤ 2 := by
    rw [show Module.finrank ℚ K = _ from adjoin.finrank hint]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ z he) mh.ne_zero).trans_eq (natDegree_X_pow_sub_C d)
  let w : K := ⟨z,mem_adjoin_simple_self ℚ z⟩
  have hw : w^2 = algebraMap ℚ K d := Subtype.ext hz
  have hw0 : w ≠ 0 := fun e => (_root_.map_ne_zero (algebraMap ℚ K)).mpr hd (by simpa [e] using hw.symm)
  let T := (S.extendScalars K).affine 1 w 1 (-w) 0 0 (by
    have h2 : (2 : K) ≠ 0 := by norm_num
    intro e
    apply mul_ne_zero h2 hw0
    linear_combination -e)
  apply T.not_hyperbola_22 hdim size (algebraMap ℚ K k)
  intro p
  have eqn := congrArg (algebraMap ℚ K) (h p)
  simp only [map_sub,map_mul,map_pow] at eqn
  simp only [T,affine,extendScalars,one_mul,add_zero]
  linear_combination eqn - (algebraMap ℚ K (S.y p))^2 * hw

private theorem not_quadratic_x (size : Fintype.card I ≤ 22) {a : ℚ} (ha : a ≠ 0)
    (b c d e f : ℚ) (h : ∀ p, a*S.x p^2+b*S.x p*S.y p+c*S.y p^2+d*S.x p+e*S.y p+f=0) : False := by
  let T := S.affine (2*a) b 0 1 d 0 (by simpa using mul_ne_zero (by norm_num : (2:ℚ) ≠ 0) ha)
  let Δ := b^2-4*a*c
  let g := 2*b*d-4*a*e
  let k := d^2-4*a*f
  have hh (p : I) : T.x p ^ 2 = Δ*T.y p^2+g*T.y p+k := by
    dsimp [T,affine,Δ,g,k]
    linear_combination 4*a*h p
  by_cases hd : Δ = 0
  · exact T.not_parabola g k (by simpa [hd] using hh)
  let U := T.affine 1 0 0 1 0 (g/(2*Δ)) (by norm_num)
  apply U.not_difference_squares size Δ (k-g^2/(4*Δ)) hd
  intro p
  change (1*T.x p+0*T.y p+0)^2-Δ*(0*T.x p+1*T.y p+g/(2*Δ))^2 = _
  simp only [one_mul,zero_mul,add_zero,zero_add]
  rw [hh]
  field_simp [hd]
  ring

theorem conic_coefficients_zero_22 (size : Fintype.card I ≤ 22) (a b c d e f : ℚ)
    (h : ∀ p, a*S.x p^2+b*S.x p*S.y p+c*S.y p^2+d*S.x p+e*S.y p+f=0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  by_cases ha : a = 0
  case neg => exact (S.not_quadratic_x size ha b c d e f h).elim
  by_cases hc : c = 0
  case neg =>
    let T := S.affine 0 1 1 0 0 0 (by norm_num)
    apply (T.not_quadratic_x size hc b a e d f ?_).elim
    intro p
    dsimp [T,affine]
    linear_combination h p
  subst a; subst c
  simp only [zero_mul,zero_add,add_zero] at h
  by_cases hb : b = 0
  case neg =>
    let T := S.affine b 0 0 1 e (d/b) (by simpa using hb)
    apply (T.not_hyperbola_22 (by simp) size (e*d/b-f) ?_).elim
    intro p
    change (b*S.x p+0*S.y p+e)*(0*S.x p+1*S.y p+d/b) = _
    field_simp [hb]
    linear_combination b*(h p)
  subst b
  simp only [zero_mul,zero_add] at h
  by_cases hd : d = 0
  case neg =>
    let T := S.affine d e 0 1 0 0 (by simpa using hd)
    apply (T.x_nonconstant (-f) ?_).elim
    intro p
    dsimp [T,affine]; linear_combination h p
  subst d
  by_cases he : e = 0
  case neg =>
    let T := S.affine 0 e 1 0 0 0 (by simpa using he)
    apply (T.x_nonconstant (-f) ?_).elim
    intro p
    dsimp [T,affine]; linear_combination h p
  subst e
  simpa using h (Classical.arbitrary I)

#print axioms conic_coefficients_zero_22
end
end XrayMath.Ghost.ChordChart
