import XrayMath.Ghost.Cubics

namespace XrayMath.Ghost
noncomputable section
open MvPolynomial

def normalizedCoeff (D : SevenDirections) (r : ℕ) : ℚ :=
  (∏ i, pairing (D i) (Polynomial.X : Polynomial ℚ) 1).coeff r / (Nat.choose 7 r : ℕ)

def HankelFull (D : SevenDirections) : Prop :=
  ∀ c : Fin 4 → ℚ, (∀ i : Fin 5, ∑ j, c j * normalizedCoeff D (i.val+j.val) = 0) → c = 0

private def powerIndex (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a,b]
private def index3 (j : Fin 4) := powerIndex j.val (3-j.val)

private theorem index3_inj : Function.Injective index3 := by
  intro i j h
  exact Fin.ext (congrArg (fun d : Fin 2 →₀ ℕ => d 0) h)

private def top (q : PlanePoly) : PlanePoly := ∑ j, monomial (index3 j) (q.coeff (index3 j))

private theorem lower_degree (q : PlanePoly) (hq : q.totalDegree ≤ 3) :
    (q - top q).totalDegree ≤ 2 := by
  classical
  apply Finset.sup_le
  intro d hd
  have hw : ∀ d : Fin 2 →₀ ℕ, d.sum (fun _ e => e) = d 0 + d 1 :=
    fun d => by simp [Finsupp.sum_fintype, Fin.sum_univ_two]
  change d.sum (fun _ e => e) ≤ 2
  rw [hw]
  by_contra! he
  apply mem_support_iff.mp hd
  rw [MvPolynomial.coeff_sub, top, coeff_sum]
  by_cases h3 : d 0 + d 1 = 3
  · let i : Fin 4 := ⟨d 0, by omega⟩
    have hi : index3 i = d := by
      ext x; fin_cases x <;> simp [index3, powerIndex, i] <;> omega
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hji
      simp [coeff_monomial, ← hi, index3_inj.eq_iff, hji]
    · simp
  · have hq0 : q.coeff d = 0 := notMem_support_iff.mp (fun hd' => by
      have := (le_totalDegree hd').trans hq
      rw [hw] at this
      omega)
    have hne (j : Fin 4) : index3 j ≠ d := by
      rintro rfl
      simp [index3, powerIndex] at he h3
      omega
    simp [hq0, coeff_monomial, hne]

private theorem exact_cubic {F G : Finset Point} (hsmall : F.card ≤ 9) (h : MatchesThrough F G 6) :
    ∃ q : PlanePoly, q.totalDegree = 3 ∧ ∀ p ∈ F ∪ G, atSite q p = 0 := by
  obtain ⟨r, hr, he⟩ := cubic_kernel_nontrivial F hsmall
  have hdeg := (mem_restrictTotalDegree ..).mp r.prop
  have hr0 : r.val ≠ 0 := fun h => hr (Subtype.ext h)
  have hf (p : Point) (hp : p ∈ F) : atSite r.val p = 0 := congrFun he (⟨p,hp⟩ : F)
  refine ⟨r.val * X 0 ^ (3-r.val.totalDegree), ?_, ?_⟩
  · rw [totalDegree_mul_of_isDomain hr0 (pow_ne_zero _ (X_ne_zero _)), totalDegree_X_pow]
    omega
  · intro p hp
    have hv := (Finset.mem_union.mp hp).elim (hf p) (cubic_transfer h hdeg hf p)
    simpa only [atSite, map_mul] using
      (show atSite r.val p * atSite (X 0 ^ (3-r.val.totalDegree)) p = 0 by rw [hv, zero_mul])

private def signed (F G : Finset Point) : PlanePoly →ₗ[ℚ] ℚ :=
  (∑ p ∈ F, (MvPolynomial.aeval ![(p.1 : ℚ), (p.2 : ℚ)]).toLinearMap) -
  (∑ p ∈ G, (MvPolynomial.aeval ![(p.1 : ℚ), (p.2 : ℚ)]).toLinearMap)

private theorem signed_apply (F G : Finset Point) (q : PlanePoly) :
    signed F G q = ∑ p ∈ F, atSite q p - ∑ p ∈ G, atSite q p := by
  simp [signed, atSite, LinearMap.sum_apply, aeval_eq_eval]

private theorem signed_monomials (F G : Finset Point) (a b c d : ℕ) (w : ℚ) :
    signed F G (monomial (powerIndex a b) w * monomial (powerIndex c d) 1) =
    w * mixed F G (a+c) (b+d) := by
  rw [signed_apply]
  simp [atSite, eval_monomial, powerIndex, Finsupp.prod_fintype, Fin.prod_univ_two,
    mixed, mul_sub, Finset.mul_sum, pow_add, mul_assoc, mul_left_comm, mul_comm]

theorem matches_seven_of_hankel {D : SevenDirections} {F G : Finset Point} (hd : Nonparallel D)
    (hx : EqualXRays D F G) (hsmall : F.card ≤ 9) (hrank : HankelFull D) :
    MatchesThrough F G 7 := by
  have h6 := matches_six hd hx
  obtain ⟨q, hq, hz⟩ := exact_cubic hsmall h6
  obtain ⟨s, hs⟩ := moment_seven (A := Polynomial ℚ) hd hx
  have he := hs Polynomial.X 1
  have hm (r : ℕ) (hr : r ≤ 7) :
      mixed F G r (7-r) = s * normalizedCoeff D r := by
    have hc := congrArg (fun p : Polynomial ℚ => p.coeff r) he
    change (moment F G 7 Polynomial.X 1).coeff r =
      (Polynomial.C s * _).coeff r at hc
    rw [coeff_moment, Polynomial.coeff_C_mul] at hc
    unfold normalizedCoeff
    rw [← mul_div_assoc, eq_div_iff]
    · linarith
    · exact_mod_cast (Nat.choose_pos hr).ne'
  have hs0 : s = 0 := by
    by_contra hn
    have ht := hrank (fun j => q.coeff (index3 j)) (by
      intro i
      let m : PlanePoly := monomial (powerIndex i.val (4-i.val)) 1
      have hmdeg : m.totalDegree ≤ 4 := by
        apply (totalDegree_monomial_le ..).trans
        simp [powerIndex, Finsupp.sum_fintype, Fin.sum_univ_two]
        omega
      have hlow := h6 ((q-top q)*m) ((totalDegree_mul ..).trans
        (Nat.add_le_add (lower_degree q hq.le) hmdeg))
      have hzero : signed F G (q*m) = 0 := by
        rw [signed_apply]
        have vanish (S : Finset Point) (hS : S ⊆ F ∪ G) : ∑ p ∈ S, atSite (q*m) p = 0 := by
          apply Finset.sum_eq_zero
          intro p hp
          simp only [atSite, map_mul]
          change atSite q p * atSite m p = 0
          rw [hz p (hS hp), zero_mul]
        rw [vanish F Finset.subset_union_left, vanish G Finset.subset_union_right, sub_zero]
      have eqn := sub_eq_zero.mpr hlow
      rw [← signed_apply, sub_mul, map_sub, hzero, zero_sub, neg_eq_zero] at eqn
      simp only [top, Finset.sum_mul, map_sum, m, index3, signed_monomials] at eqn
      have term (j : Fin 4) : mixed F G (j.val+i.val) (3-j.val+(4-i.val)) =
          s * normalizedCoeff D (i.val+j.val) := by
        rw [Nat.add_comm j.val i.val, show 3-j.val+(4-i.val) = 7-(i.val+j.val) by omega]
        exact hm _ (by omega)
      simp_rw [term, mul_left_comm _ s, ← Finset.mul_sum] at eqn
      exact (mul_eq_zero.mp eqn).resolve_left hn)
    have ht0 : top q = 0 := by
      unfold top
      exact Finset.sum_eq_zero fun i _ => by simp [show q.coeff (index3 i) = 0 from congrFun ht i]
    have hl := lower_degree q hq.le
    rw [ht0, sub_zero, hq] at hl
    omega
  apply matches_of_forms
  intro k hk
  rcases lt_or_eq_of_le hk with hk | rfl
  · exact moment_low hd hx (by omega) _ _
  · simpa [hs0] using he

#print axioms matches_seven_of_hankel
end
end XrayMath.Ghost
