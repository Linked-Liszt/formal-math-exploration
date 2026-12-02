import XrayMath.Ghost.Cubics

namespace XrayMath.Ghost8
open Ghost (Point MatchesThrough atSite PlanePoly)
open MvPolynomial
noncomputable section
abbrev V (j : ℕ) := restrictTotalDegree (Fin 2) ℚ j

theorem square_transfer {F G : Finset Point} {j : ℕ} (h : MatchesThrough F G (2*j))
    {q : PlanePoly} (hq : q.totalDegree ≤ j) (hf : ∀ p ∈ F, atSite q p = 0) :
    ∀ p ∈ G, atSite q p = 0 := by
  have he := h (q^2) ((MvPolynomial.totalDegree_pow q 2).trans (by omega))
  simp only [atSite, map_pow] at he
  change ∑ p ∈ F, atSite q p ^ 2 = ∑ p ∈ G, atSite q p ^ 2 at he
  rw [Finset.sum_eq_zero (fun p hp => by rw [hf p hp]; norm_num)] at he
  intro p hp
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (atSite q i))).mp he.symm p hp
  exact (sq_eq_zero_iff.mp this)

def evaluate (j : ℕ) (S : Finset Point) : V j →ₗ[ℚ] (S → ℚ) where
  toFun q p := atSite q.val p.val
  map_add' q r := by ext; simp [atSite]
  map_smul' c q := by ext; simp [atSite]

def vanishing (j : ℕ) (F G : Finset Point) : Submodule ℚ (V j) := LinearMap.ker (evaluate j (F ∪ G))

theorem vanishing_eq {j : ℕ} {F G : Finset Point} (h : MatchesThrough F G (2*j)) :
    vanishing j F G = LinearMap.ker (evaluate j F) := by
  ext q
  change (evaluate j (F ∪ G) q = 0) ↔ evaluate j F q = 0
  have hz (S : Finset Point) : evaluate j S q = 0 ↔ ∀ p ∈ S, atSite q.val p = 0 := by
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
      (square_transfer h ((mem_restrictTotalDegree ..).mp q.prop) hf p)

theorem four_quartics {F G : Finset Point} (h : MatchesThrough F G 8) (hn : F.card ≤ 11) :
    4 ≤ Module.finrank ℚ (vanishing 4 F G) := by
  rw [vanishing_eq h]
  have hr := (evaluate 4 F).finrank_range_add_finrank_ker
  have hb := Submodule.finrank_le (LinearMap.range (evaluate 4 F))
  rw [Module.finrank_pi, Fintype.card_coe] at hb
  have dim : Module.finrank ℚ (V 4) = 15 := Ghost.bounded_dimension 4 (by decide)
  rw [dim] at hr
  omega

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

private theorem eval_not_onto {j : ℕ} {F G : Finset Point}
    (h : MatchesThrough F G (2*j+1)) {p : Point} (hp : p ∈ F) {l : PlanePoly}
    (hl : l.totalDegree ≤ 1) (hlp : atSite l p = 0) (hpos : ∀ z ∈ G, 0 < atSite l z) :
    ¬ Function.Surjective (evaluate j F) := by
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
  have hback := square_transfer (j := j) (F := G) (G := F) (fun r hr => (h r (by omega)).symm) hq vanish p hp
  simp [hv p hp] at hback

theorem evaluation_rank_eq {j : ℕ} {F G : Finset Point} (h : MatchesThrough F G (2*j)) :
    Module.finrank ℚ (evaluate j (F ∪ G)).range = Module.finrank ℚ (evaluate j F).range := by
  have hu := (evaluate j (F ∪ G)).finrank_range_add_finrank_ker
  have hf := (evaluate j F).finrank_range_add_finrank_ker
  change _ + Module.finrank ℚ (vanishing j F G) = _ at hu
  rw [vanishing_eq h] at hu
  omega

theorem evaluation_rank_le {j : ℕ} {F G : Finset Point} (h : MatchesThrough F G (2*j)) :
    Module.finrank ℚ (evaluate j (F ∪ G)).range ≤ F.card := by
  rw [evaluation_rank_eq h]
  simpa using Submodule.finrank_le (evaluate j F).range

theorem evaluation_rank_lt {j : ℕ} {F G : Finset Point} (h : MatchesThrough F G (2*j+1))
    (hd : Disjoint F G) (hf : F.Nonempty) (hc : F.card = G.card) :
    Module.finrank ℚ (evaluate j (F ∪ G)).range < F.card := by
  obtain ⟨p,hp,l,hl,hlp,hpos⟩ := exposed (F ∪ G) (hf.mono Finset.subset_union_left)
  have strict (A B : Finset Point) (hm : MatchesThrough A B (2*j+1)) (hpA : p ∈ A)
      (hB : ∀ z ∈ B, 0 < atSite l z) : Module.finrank ℚ (evaluate j (A ∪ B)).range < A.card := by
    rw [evaluation_rank_eq (fun q hq => hm q (by omega))]
    have hne := eval_not_onto hm hpA hl hlp hB
    simpa using Submodule.finrank_lt (show (evaluate j A).range ≠ ⊤ from
      fun e => hne (LinearMap.range_eq_top.mp e))
  rcases Finset.mem_union.mp hp with ha | hb
  · exact strict _ _ h ha fun z hz => hpos z (Finset.mem_union_right _ hz)
      (fun e => Finset.disjoint_left.mp hd ha (e ▸ hz))
  · rw [Finset.union_comm, hc]
    exact strict _ _ (fun q hq => (h q hq).symm) hb fun z hz => hpos z (Finset.mem_union_left _ hz)
      (fun e => Finset.disjoint_left.mp hd (e ▸ hz) hb)

#print axioms evaluation_rank_le
#print axioms evaluation_rank_lt
#print axioms four_quartics
end
end XrayMath.Ghost8
