import XrayMath.Ghost.Chords

namespace XrayMath.Ghost
noncomputable section

theorem quadratic_roots_bound_22 (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (dim : Module.finrank ℚ K ≤ 2) (n : ℕ) [NeZero n] (hn : n ≤ 22) :
    Nat.card (rootsOfUnity n K) ≤ 6 := by
  let m := Nat.card (rootsOfUnity n K)
  have hm : m ≤ 22 := (card_rootsOfUnity K n).trans hn
  have hpos : 0 < m := Nat.card_pos
  obtain ⟨⟨z,hz⟩,hgen⟩ := (rootsOfUnity.isCyclic K n).exists_ofOrder_eq_natCard
  rw [← IsPrimitiveRoot.iff_orderOf, ← IsPrimitiveRoot.coe_submonoidClass_iff,
    ← IsPrimitiveRoot.coe_units_iff] at hgen
  have hi : Irreducible (Polynomial.cyclotomic (Nat.lcm m m) ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by simpa using hpos)
  have ht := hgen.lcm_totient_le_finrank hgen hi
  change (Nat.lcm m m).totient ≤ Module.finrank ℚ K at ht
  rw [Nat.lcm_self] at ht
  have check : ∀ k : Fin 23, k.val.totient ≤ 2 → k.val ≤ 6 := by decide
  exact check ⟨m,by omega⟩ (ht.trans dim)

namespace ChordChart
variable {I K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    [Fintype I] [Nonempty I] (S : ChordChart I K)

theorem not_hyperbola_22 (dim : Module.finrank ℚ K ≤ 2) (size : Fintype.card I ≤ 22)
    (c : K) (curve : ∀ p, S.x p * S.y p = c) : False := by
  classical
  have nz (i : Fin 7) : S.u i ≠ 0 ∧ S.v i ≠ 0 := by
    have direction : S.u i ≠ 0 ∨ S.v i ≠ 0 := by
      by_contra! h
      let j : Fin 7 := if i = 0 then 1 else 0
      have hij : i ≠ j := by by_cases hi : i = 0 <;> simp [j,hi]
      exact S.independent i j hij (by simp [h.1,h.2])
    constructor
    · intro hu
      apply S.x_nonconstant 0
      intro p
      obtain ⟨q,t,ht,hx,hy⟩ := S.partner i p
      have e := (curve q).trans (curve p).symm
      rw [hx,hy,hu,mul_zero,add_zero] at e
      have h : S.x p * (t*S.v i) = 0 := by linear_combination e
      exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero ht (direction.resolve_left (by simp [hu])))
    · intro hv
      let T := S.affine 0 1 1 0 0 0 (by norm_num)
      apply T.x_nonconstant 0
      intro p
      obtain ⟨q,t,ht,hx,hy⟩ := S.partner i p
      have e := (curve q).trans (curve p).symm
      rw [hx,hy,hv,mul_zero,add_zero] at e
      have h : (t*S.u i)*S.y p = 0 := by linear_combination e
      simpa [T,affine] using (mul_eq_zero.mp h).resolve_left (mul_ne_zero ht (direction.resolve_right (by simp [hv])))
  let r (i : Fin 7) := -S.u i / S.v i
  have rn (i : Fin 7) : r i ≠ 0 := div_ne_zero (neg_ne_zero.mpr (nz i).1) (nz i).2
  have ri : Function.Injective r := by
    intro i j he
    by_contra hij
    have h := (div_eq_div_iff (nz i).2 (nz j).2).mp he
    apply S.independent i j hij
    linear_combination -h
  have pair (i : Fin 7) (p : I) : ∃ q, S.x q = r i * S.y p ∧ S.x p = r i * S.y q := by
    obtain ⟨q,t,ht,hx,hy⟩ := S.partner i p
    have h : t*(S.v i*S.x q+S.u i*S.y p) = 0 := by
      have e := (curve q).trans (curve p).symm
      rw [hx,hy] at e
      rw [hx]; linear_combination e
    have h' := (mul_eq_zero.mp h).resolve_left ht
    refine ⟨q,?_,?_⟩
    · dsimp [r]; field_simp [(nz i).2]; linear_combination h'
    · dsimp [r]; field_simp [(nz i).2]; rw [hy]; rw [hx] at h'; linear_combination h'
  let A := (Finset.univ.image S.y).erase 0
  let B := (Finset.univ.image S.x).erase 0
  have eqn (i : Fin 7) : A.image (r i * ·) = B := by
    ext z
    simp only [A,B,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨hn,⟨p,rfl⟩⟩,rfl⟩
      obtain ⟨q,hq,_⟩ := pair i p
      exact ⟨mul_ne_zero (rn i) hn, q, hq⟩
    · rintro ⟨hn,p,rfl⟩
      obtain ⟨q,_,hq⟩ := pair i p
      exact ⟨_,⟨fun h => hn (by rw [hq,h,mul_zero]),⟨q,rfl⟩⟩, hq.symm⟩
  have hB : B.Nonempty := by
    obtain ⟨p,hp⟩ := not_forall.mp (S.x_nonconstant 0)
    exact ⟨_,Finset.mem_erase.mpr ⟨hp,Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩⟩
  have hA : A.Nonempty := Finset.image_nonempty.mp (eqn 0 ▸ hB)
  let n := A.card
  let : NeZero n := ⟨hA.card_pos.ne'⟩
  have hn : n ≤ 22 := (Finset.card_le_card (Finset.erase_subset ..)).trans
    (Finset.card_image_le.trans (Finset.card_univ.trans_le size))
  have prodA : ∏ z ∈ A, z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ hz => (Finset.mem_erase.mp hz).1
  have prodEq (i : Fin 7) : r i ^ n * (∏ z ∈ A,z) = ∏ z ∈ B,z := by
    rw [← eqn i, Finset.prod_image (fun _ _ _ _ h => mul_left_cancel₀ (rn i) h),
      Finset.prod_mul_distrib, Finset.prod_const]
  let f (i : Fin 7) : rootsOfUnity n K := rootsOfUnity.mkOfPowEq (r i / r 0) (by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (rn 0))]
    exact mul_right_cancel₀ prodA ((prodEq i).trans (prodEq 0).symm))
  have inj : Function.Injective f := by
    intro i j h
    have he := congrArg (fun u : rootsOfUnity n K => ((u : Kˣ) : K)) h
    exact ri ((div_left_inj₀ (rn 0)).mp he)
  have hc := Nat.card_le_card_of_injective _ inj
  simp only [Nat.card_fin] at hc
  have hb := quadratic_roots_bound_22 K dim n hn
  omega

#print axioms quadratic_roots_bound_22
#print axioms not_hyperbola_22
end ChordChart
end
end XrayMath.Ghost
