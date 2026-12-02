import XrayMath.Ghost.Integration

namespace XrayMath.Ghost
noncomputable section
open MvPolynomial

abbrev Cubic := restrictTotalDegree (Fin 2) ℚ 3

private abbrev Triangle (n : ℕ) :=
  {p : Fin (n+1) × Fin (n+1) // p.1.val + p.2.val ≤ n}

private def exponents (n : ℕ) :
    {d : Fin 2 →₀ ℕ // d.sum (fun _ e => e) ≤ n} ≃ Triangle n where
  toFun d := by
    have h : d.val 0 + d.val 1 ≤ n := by simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using d.prop
    exact ⟨(⟨d.val 0, by omega⟩, ⟨d.val 1, by omega⟩), h⟩
  invFun p := ⟨Finsupp.equivFunOnFinite.symm ![p.val.1.val, p.val.2.val], by
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using p.prop⟩
  left_inv d := by ext i; fin_cases i <;> simp
  right_inv p := by ext <;> simp

theorem bounded_dimension (n : ℕ) (hn : n ≤ 9) :
    Module.finrank ℚ (restrictTotalDegree (Fin 2) ℚ n) = (n+1)*(n+2)/2 := by
  unfold restrictTotalDegree
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℚ _)]
  apply (Nat.card_congr (exponents n)).trans
  rw [Nat.card_eq_fintype_card]
  interval_cases n <;> decide

theorem cubic_dimension : Module.finrank ℚ Cubic = 10 := by
  exact bounded_dimension 3 (by decide)

def evaluate (S : Finset Point) : Cubic →ₗ[ℚ] (S → ℚ) where
  toFun q p := atSite q.val p.val
  map_add' q r := by ext; simp [atSite]
  map_smul' c q := by ext; simp [atSite]

theorem cubic_kernel_nontrivial (S : Finset Point) (hs : S.card ≤ 9) :
    ∃ q : Cubic, q ≠ 0 ∧ evaluate S q = 0 := by
  have hr := (evaluate S).finrank_range_add_finrank_ker
  have hb := Submodule.finrank_le (LinearMap.range (evaluate S))
  rw [Module.finrank_pi, Fintype.card_coe] at hb
  rw [cubic_dimension] at hr
  have hn : Nontrivial (LinearMap.ker (evaluate S)) := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℚ _)
  obtain ⟨q, hq⟩ := exists_ne (0 : LinearMap.ker (evaluate S))
  exact ⟨q.val, fun h => hq (Subtype.ext h), q.prop⟩

def commonCubics (F G : Finset Point) : Submodule ℚ Cubic := LinearMap.ker (evaluate (F ∪ G))

theorem commonCubics_eq {F G : Finset Point} (h : MatchesThrough F G 6) :
    commonCubics F G = LinearMap.ker (evaluate F) := by
  ext q
  change (evaluate (F ∪ G) q = 0) ↔ evaluate F q = 0
  have hz (S : Finset Point) : evaluate S q = 0 ↔ ∀ p ∈ S, atSite q.val p = 0 := by
    constructor
    · intro he p hp
      exact congrFun he (⟨p,hp⟩ : S)
    · intro he
      exact funext fun p => he p.val p.prop
  rw [hz, hz]
  constructor
  · intro hu p hp
    exact hu p (Finset.mem_union_left _ hp)
  · intro hf p hp
    exact (Finset.mem_union.mp hp).elim (hf p)
      (cubic_transfer h ((mem_restrictTotalDegree ..).mp q.prop) hf p)

private theorem exposed (S : Finset Point) (hs : S.Nonempty) :
    ∃ p ∈ S, ∃ l : PlanePoly, l.totalDegree ≤ 1 ∧ atSite l p = 0 ∧
      ∀ z ∈ S, z ≠ p → 0 < atSite l z := by
  let bad (z : Point × Point) : ℚ := ((z.2.1 : ℚ) - z.1.1) / (z.1.2 - z.2.2)
  obtain ⟨s, hslope⟩ := Infinite.exists_notMem_finset ((S ×ˢ S).image bad)
  let f (z : Point) : ℚ := z.1 + s * z.2
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image S f hs
  let l : PlanePoly := X 0 + C s * X 1 - C (f p)
  have ev (z : Point) : atSite l z = f z - f p := by simp [atSite, l, f]
  refine ⟨p, hp, l, ?_, by simp [ev], fun z hz hzp => ?_⟩
  · apply (totalDegree_sub ..).trans
    apply max_le _ (by simp)
    apply (totalDegree_add ..).trans
    exact max_le (by simp) ((totalDegree_mul ..).trans (by simp))
  · rw [ev, sub_pos]
    apply lt_of_le_of_ne (hmin z hz)
    intro he
    dsimp [f] at he
    by_cases hy : z.2 = p.2
    · apply hzp
      apply Prod.ext _ hy
      rw [hy] at he
      exact_mod_cast (show (z.1 : ℚ) = p.1 by linarith)
    · apply hslope
      refine Finset.mem_image.mpr ⟨(p,z), Finset.mem_product.mpr ⟨hp,hz⟩, ?_⟩
      apply (div_eq_iff ?_).mpr
      · linarith
      · exact sub_ne_zero.mpr (by exact_mod_cast Ne.symm hy)

private theorem eval_not_onto {F G : Finset Point}
    (h : MatchesThrough F G 7) {p : Point} (hp : p ∈ F) {l : PlanePoly}
    (hl : l.totalDegree ≤ 1) (hlp : atSite l p = 0) (hpos : ∀ z ∈ G, 0 < atSite l z) :
    ¬ Function.Surjective (evaluate F) := by
  classical
  intro onto
  obtain ⟨q, he⟩ := onto (fun z : F => if z.val = p then 1 else 0)
  have hv (z : Point) (hz : z ∈ F) : atSite q.val z = if z = p then 1 else 0 := congrFun he ⟨z,hz⟩
  have hq := (mem_restrictTotalDegree ..).mp q.prop
  have hs := totalDegree_pow q.val 2
  have hw := h (l * q.val ^ 2) ((totalDegree_mul ..).trans (by omega))
  simp only [atSite, map_mul, map_pow] at hw
  change ∑ z ∈ F, atSite l z * atSite q.val z ^ 2 = ∑ z ∈ G, atSite l z * atSite q.val z ^ 2 at hw
  have hterm (z : Point) (hz : z ∈ F) : atSite l z * atSite q.val z ^ 2 = 0 := by
    rw [hv z hz]
    split
    · subst z; simp [hlp]
    · norm_num
  rw [Finset.sum_eq_zero hterm] at hw
  have vanish (z : Point) (hz : z ∈ G) : atSite q.val z = 0 := by
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y hy => mul_nonneg (hpos y hy).le (sq_nonneg (atSite q.val y)))).mp hw.symm z hz
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left (hpos z hz).ne')
  have hback := cubic_transfer (F := G) (G := F) (fun r hr => (h r (by omega)).symm) hq vanish p hp
  simp [hv p hp] at hback

theorem two_common_cubics {F G : Finset Point} (hfg : Disjoint F G) (hf : F.Nonempty)
    (hcard : F.card = G.card) (hsmall : F.card ≤ 9) (h : MatchesThrough F G 7) :
    2 ≤ Module.finrank ℚ (commonCubics F G) := by
  obtain ⟨p, hp, l, hl, hlp, hpos⟩ := exposed (F ∪ G) (hf.mono Finset.subset_union_left)
  have dim (A B : Finset Point) (he : MatchesThrough A B 7)
      (ha : A.card ≤ 9) (hpA : p ∈ A) (hB : ∀ z ∈ B, 0 < atSite l z) :
      2 ≤ Module.finrank ℚ (commonCubics A B) := by
    have hne := eval_not_onto he hpA hl hlp hB
    have hb := Submodule.finrank_lt (show LinearMap.range (evaluate A) ≠ ⊤ from
      fun ht => hne (LinearMap.range_eq_top.mp ht))
    rw [Module.finrank_pi, Fintype.card_coe] at hb
    have hr := (evaluate A).finrank_range_add_finrank_ker
    rw [cubic_dimension] at hr
    rw [commonCubics_eq (fun q hq => he q (by omega))]
    omega
  rcases Finset.mem_union.mp hp with hF | hG
  · exact dim F G h hsmall hF fun z hz => hpos z (Finset.mem_union_right _ hz)
      (fun e => Finset.disjoint_left.mp hfg hF (e ▸ hz))
  · rw [show commonCubics F G = commonCubics G F by unfold commonCubics; rw [Finset.union_comm F G]]
    exact dim G F (fun q hq => (h q hq).symm) (by omega) hG fun z hz =>
      hpos z (Finset.mem_union_left _ hz) (fun e => Finset.disjoint_left.mp hfg (e ▸ hz) hG)

#print axioms cubic_dimension
#print axioms cubic_kernel_nontrivial
#print axioms two_common_cubics
end
end XrayMath.Ghost
