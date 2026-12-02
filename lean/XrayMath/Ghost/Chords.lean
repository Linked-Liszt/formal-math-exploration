import XrayMath.Ghost.Statement

namespace XrayMath.Ghost
noncomputable section

/-- Coordinates of sites and directions over a field, with a second site on each chord. -/
structure ChordChart (I K : Type*) [Field K] where
  x : I → K
  y : I → K
  u : Fin 7 → K
  v : Fin 7 → K
  independent : ∀ i j, i ≠ j → u i * v j - v i * u j ≠ 0
  partner : ∀ i p, ∃ q t, t ≠ 0 ∧ x q = x p + t*u i ∧ y q = y p + t*v i

namespace ChordChart
variable {I K : Type*} [Field K] (S : ChordChart I K)

def affine (a b c d e f : K) (hd : a*d-b*c ≠ 0) : ChordChart I K where
  x p := a*S.x p+b*S.y p+e
  y p := c*S.x p+d*S.y p+f
  u i := a*S.u i+b*S.v i
  v i := c*S.u i+d*S.v i
  independent i j hij := by
    convert mul_ne_zero hd (S.independent i j hij) using 1
    ring
  partner i p := by
    obtain ⟨q,t,ht,hx,hy⟩ := S.partner i p
    exact ⟨q,t,ht,by rw [hx,hy]; ring,by rw [hx,hy]; ring⟩

theorem transverse_pair :
    ∃ i j, i ≠ j ∧ S.u i ≠ 0 ∧ S.u j ≠ 0 := by
  have other {i j} (hij : i ≠ j) (h : S.u i = 0) : S.u j ≠ 0 := by
    intro he
    exact S.independent i j hij (by simp [h,he])
  by_cases h : S.u 0 = 0
  · exact ⟨1,2,by decide,other (by decide : (0 : Fin 7) ≠ 1) h,other (by decide : (0 : Fin 7) ≠ 2) h⟩
  by_cases h' : S.u 1 = 0
  · exact ⟨0,2,by decide,h,other (by decide : (1 : Fin 7) ≠ 2) h'⟩
  exact ⟨0,1,by decide,h,h'⟩

theorem x_nonconstant [Nonempty I] (a : K) : ¬ ∀ p, S.x p = a := by
  intro ha
  obtain ⟨i,_,_,hi,_⟩ := S.transverse_pair
  obtain ⟨q,t,ht,hq,_⟩ := S.partner i (Classical.arbitrary I)
  rw [ha,ha] at hq
  exact (mul_ne_zero ht hi) (by linear_combination -hq)

private theorem slope_ne {i j} (hij : i ≠ j) (hi : S.u i ≠ 0) (hj : S.u j ≠ 0) :
    S.v i / S.u i ≠ S.v j / S.u j := by
  intro he
  have := (div_eq_div_iff hi hj).mp he
  apply S.independent i j hij
  linear_combination -this

variable [Fintype I] [Nonempty I] [CharZero K]

private theorem shift_unique [DecidableEq K] {A : Finset K} (ha : A.Nonempty) {a b : K}
    (he : A.image (· + a) = A.image (· + b)) : a = b := by
  have eqn := congrArg (fun U : Finset K => ∑ z ∈ U, z) he
  simp only [Finset.sum_image (fun _ _ _ _ e => add_right_cancel e), Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, add_right_inj] at eqn
  exact mul_left_cancel₀ (by exact_mod_cast ha.card_pos.ne' : (A.card : K) ≠ 0) eqn

theorem not_two_levels (h k : K) (levels : ∀ p, S.x p = h ∨ S.x p = k) : False := by
  classical
  have hne : h ≠ k := by
    rintro rfl
    exact S.x_nonconstant h (fun p => (levels p).elim id id)
  let row (a : K) := (Finset.univ.filter (fun p => S.x p = a)).image S.y
  have nonempty : (row h).Nonempty := by
    obtain ⟨p,hp⟩ := not_forall.mp (S.x_nonconstant k)
    exact ⟨S.y p,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(levels p).resolve_right hp⟩)⟩
  have step (i : Fin 7) (hi : S.u i ≠ 0) (p : I) : ∃ q,
      S.x q ≠ S.x p ∧ S.y q = S.y p + (S.x q-S.x p)*(S.v i/S.u i) := by
    obtain ⟨q,t,ht,hx,hy⟩ := S.partner i p
    refine ⟨q,fun eq => (mul_ne_zero ht hi) (by rw [eq] at hx; linear_combination -hx), ?_⟩
    rw [hx,hy]
    field_simp
    ring
  have roweq (i : Fin 7) (hi : S.u i ≠ 0) :
      (row h).image (· + (k-h)*(S.v i/S.u i)) = row k := by
    ext z
    simp only [row, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      obtain ⟨q,hq,he⟩ := step i hi p
      rw [hp] at hq he
      have eq := (levels q).resolve_left hq
      exact ⟨q,eq,by rwa [eq] at he⟩
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨q,hq,he⟩ := step i hi p
      rw [hp] at hq he
      have eq := (levels q).resolve_right hq
      rw [eq] at he
      exact ⟨_,⟨q,eq,rfl⟩,by rw [he]; ring⟩
  obtain ⟨i,j,hij,hi,hj⟩ := S.transverse_pair
  have he := shift_unique nonempty ((roweq i hi).trans (roweq j hj).symm)
  exact S.slope_ne hij hi hj (mul_left_cancel₀ (sub_ne_zero.mpr hne.symm) he)

theorem not_parabola (b c : K) (curve : ∀ p, S.x p ^ 2 = b*S.y p+c) : False := by
  classical
  let A := Finset.univ.image S.x
  have ha : (A.image Neg.neg).Nonempty :=
    (Finset.univ_nonempty.image S.x).image Neg.neg
  have reflect (i : Fin 7) (hi : S.u i ≠ 0) (p : I) :
      ∃ q, S.x q = -S.x p + b*(S.v i/S.u i) := by
    obtain ⟨q,t,ht,hx,hy⟩ := S.partner i p
    have he := curve q
    rw [hx,hy] at he
    have hz : t * (S.u i * (S.x q + S.x p) - b*S.v i) = 0 := by
      rw [hx]; linear_combination he - curve p
    have h := (mul_eq_zero.mp hz).resolve_left ht
    refine ⟨q,?_⟩
    field_simp
    linear_combination h
  have seteq (i : Fin 7) (hi : S.u i ≠ 0) :
      (A.image Neg.neg).image (· + b*(S.v i/S.u i)) = A := by
    ext z
    simp only [A,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨_,⟨p,rfl⟩,rfl⟩,rfl⟩
      exact reflect i hi p
    · rintro ⟨p,rfl⟩
      obtain ⟨q,he⟩ := reflect i hi p
      exact ⟨_,⟨_,⟨q,rfl⟩,rfl⟩,by rw [he]; ring⟩
  obtain ⟨i,j,hij,hi,hj⟩ := S.transverse_pair
  have he := shift_unique ha ((seteq i hi).trans (seteq j hj).symm)
  have hb : b = 0 := by
    by_contra hb
    exact S.slope_ne hij hi hj (mul_left_cancel₀ hb he)
  let p := Classical.arbitrary I
  apply S.not_two_levels (S.x p) (-S.x p)
  intro z
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  simpa [hb] using (curve z).trans (by simp [hb, curve p])

#print axioms not_two_levels
#print axioms not_parabola
end ChordChart
end
end XrayMath.Ghost
