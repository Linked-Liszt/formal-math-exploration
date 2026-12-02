import XrayMath.Ghost.Statement
import XrayMath.Ghost.Balance
import XrayMath.Ghost.CommonFactor
import XrayMath.Ghost.LatticeConic
import XrayMath.Ghost.Witness

namespace XrayMath.Ghost

theorem disjoint_lower_bound_proved (D : SevenDirections) (F G : Finset Point)
    (hd : Nonparallel D) (hfg : Disjoint F G) (hf : F.Nonempty)
    (hx : EqualXRays D F G) : 10 ≤ F.card := by
  by_contra! hsmall
  have hreal : Realized F.card D := ⟨hd,F,G,hfg,rfl,hx⟩
  obtain ⟨E,⟨hdE,A,B,hab,ha,he⟩,hbal⟩ := balanced_realization hreal
  have hcard := cards_eq he
  have hpos := hf.card_pos
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hm := matches_seven_of_hankel hdE he (by omega) (hankel_of_balanced hbal)
  have dim := two_common_cubics hab hA hcard (by omega) hm
  obtain ⟨q,hn,hq,hz⟩ := common_conic hab hcard hm dim
  apply hn
  apply conic_exclusion hdE hab hA he _ q hq hz
  rw [Finset.card_union_of_disjoint hab]
  omega

theorem difference_lower_bound_proved (D : SevenDirections) (F G : Finset Point)
    (hd : Nonparallel D) (hne : F ≠ G) (hx : EqualXRays D F G) :
    10 ≤ (F \ G).card :=
  difference_lower_bound_of_disjoint_bound disjoint_lower_bound_proved D F G hd hne hx

/-- The proved theorems are exactly the targets stated in `Statement.lean`. -/
theorem targets_hold : disjoint_lower_bound ∧ difference_lower_bound ∧ ten_attained :=
  ⟨disjoint_lower_bound_proved, difference_lower_bound_proved, ten_attained_proved⟩

#print axioms disjoint_lower_bound_proved
#print axioms difference_lower_bound_proved
#print axioms ten_attained_proved
#print axioms targets_hold
end XrayMath.Ghost
