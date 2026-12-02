import XrayMath.Ghost8.Statement
import XrayMath.Ghost8.Hankel
import XrayMath.Ghost8.Pairing
import XrayMath.Ghost8.Quartics
import XrayMath.Ghost8.LatticeConic
import XrayMath.Ghost8.Witness
import XrayMath.Ghost.Proved

namespace XrayMath.Ghost8
open Ghost (Point PlanePoly MatchesThrough atSite)
open MvPolynomial
noncomputable section

private theorem matches_small {D : EightDirections} {F G : Finset Point}
    (hd : Nonparallel D) (hx : EqualXRays D F G) (disj : Disjoint F G)
    (hc : F.card = G.card) (small : F.card ≤ 11) (bal : Balanced D) :
    MatchesThrough F G 8 := by
  obtain ⟨hr₃,hr₄⟩ := balanced_ranks bal
  let ev := evaluate 3 (F ∪ G)
  by_cases inj : Function.Injective ev
  · obtain ⟨s,hs⟩ := moment_eight (A := Polynomial ℚ) hd hx
    have he := hs Polynomial.X 1
    have mat : middleMoment F G = s • middleProduct D := by
      ext i j
      exact mixed_of_multiplier he _ (by omega)
    have bound := middle_rank_bound disj hc (matches_seven hd hx)
    have rank : Module.finrank ℚ ev.range = 10 :=
      (LinearMap.finrank_range_of_inj inj).trans Ghost.cubic_dimension
    have zero : s = 0 := by
      by_contra hn
      rw [mat, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hn),rank] at bound
      omega
    apply Ghost.matches_of_forms
    intro k hk
    rcases lt_or_eq_of_le hk with hk | rfl
    · exact moment_low hd hx (by omega) _ _
    · simpa [zero] using he
  · apply matches_eight_of_cubic hd hx _ hr₃
    rw [← LinearMap.ker_eq_bot] at inj
    obtain ⟨q,hq,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot inj
    have deg := (mem_restrictTotalDegree ..).mp q.prop
    have nz : q.val ≠ 0 := fun e => hn (Subtype.ext e)
    refine ⟨q.val * X 0 ^ (3-q.val.totalDegree),?_,?_⟩
    · rw [totalDegree_mul_of_isDomain nz (pow_ne_zero _ (X_ne_zero _)),totalDegree_X_pow]
      omega
    · intro p hp
      have zero : atSite q.val p = 0 := congrFun hq ⟨p,hp⟩
      exact (map_mul _ _ _).trans (mul_eq_zero_of_left zero _)

theorem disjoint_lower_bound_proved (D : EightDirections) (F G : Finset Point)
    (hd : Nonparallel D) (hfg : Disjoint F G) (hf : F.Nonempty)
    (hx : EqualXRays D F G) : 12 ≤ F.card := by
  by_contra! small
  obtain ⟨E,⟨hn,A,B,disj,ha,matchAB⟩,bal⟩ := balanced_realization
    (show Realized F.card D from ⟨hd,F,G,hfg,rfl,hx⟩)
  let D₇ : Ghost.SevenDirections := fun i => E i.castSucc
  have hn₇ : Ghost.Nonparallel D₇ := fun i j h => hn _ _ (by simpa using h)
  have hx₇ : Ghost.EqualXRays D₇ A B := fun i => matchAB i.castSucc
  have hc := Ghost.cards_eq hx₇
  have nonempty : A.Nonempty := Finset.card_pos.mp (ha ▸ hf.card_pos)
  have lb := Ghost.disjoint_lower_bound_proved D₇ A B hn₇ disj nonempty hx₇
  have moments := matches_small hn matchAB disj hc (by omega) bal
  have size := Finset.card_union_of_disjoint disj
  obtain ⟨q,nz,deg,hz⟩ := conic_of_four_quartics disj moments (by omega) (four_quartics moments (by omega))
  exact nz (Ghost.conic_exclusion_22 hn₇ disj nonempty hx₇ (by omega) q deg hz)

theorem difference_lower_bound_proved (D : EightDirections) (F G : Finset Point)
    (hd : Nonparallel D) (hne : F ≠ G) (hx : EqualXRays D F G) :
    12 ≤ (F \ G).card := by
  have hc : F.card = G.card := by simpa using Ghost.sum_projection_eq (hx 0) (fun _ => (1 : ℕ))
  apply disjoint_lower_bound_proved D _ (G \ F) hd
  · exact Finset.disjoint_left.mpr fun _ hp hq =>
      (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hq).1
  · exact Finset.sdiff_nonempty.mpr fun hs => hne (Finset.eq_of_subset_of_card_le hs hc.ge)
  · intro i
    exact Ghost.cancel_common (D := fun _ => D i) (fun _ => hx i) 0

/-- The proved theorems are exactly the targets stated in `Statement.lean`. -/
theorem targets_hold : disjoint_lower_bound ∧ difference_lower_bound ∧ twelve_attained :=
  ⟨disjoint_lower_bound_proved, difference_lower_bound_proved, twelve_attained_proved⟩

#print axioms matches_small
#print axioms disjoint_lower_bound_proved
#print axioms difference_lower_bound_proved
#print axioms twelve_attained_proved
#print axioms targets_hold
end
end XrayMath.Ghost8
