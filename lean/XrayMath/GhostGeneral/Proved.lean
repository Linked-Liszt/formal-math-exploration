import XrayMath.GhostGeneral.Asymptotic

/-! Public proofs of the five propositions frozen in Statement. -/

namespace XrayMath.GhostGeneral.Proved

theorem main : MainTarget := main_proved
theorem rank : RankTarget := rank_proved
theorem length : LengthTarget := length_proved
theorem sharp : SharpTarget := sharp_proved
theorem asymptotic : AsymptoticTarget := asymptotic_proved

#print axioms main
#print axioms rank
#print axioms length
#print axioms sharp
#print axioms asymptotic

end XrayMath.GhostGeneral.Proved
