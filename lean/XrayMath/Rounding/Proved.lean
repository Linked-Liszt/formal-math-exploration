import XrayMath.Rounding.Instances
import XrayMath.Rounding.Noise
import XrayMath.Rounding.Necessity
import XrayMath.Rounding.Examples

/-!
# Each target of `Statement.lean` and `Statement2.lean`, proved by name
-/

namespace XrayMath.Rounding

theorem decode_proved : DecodeTarget := fun _ _ _ _ _ h _ a hx =>
  ⟨decodeCoeffs_exact (K := ℝ) h hx a, decodeImage_exact (K := ℝ) h hx a⟩

theorem unique_proved : UniqueTarget := fun _ _ _ _ _ h _ _ a a' hx hx' hy =>
  unique_decomposition (K := ℝ) h hx hx' a a' hy

theorem robust_proved : RobustTarget := fun _ _ _ _ _ h hq _ a e ε hx he hε =>
  ⟨decodeCoeffs_noisy (K := ℝ) h hq hx a e ε he hε,
   fun z hz => decodeImage_noisy (K := ℝ) h hq hx a e ε he hε z hz⟩

theorem sharp_proved : SharpTarget := fun _ _ _ g i q hq hrest => sharp_limit g i q hq hrest

theorem grid55_proved : Grid55Target := grid55

theorem grid79_proved : Grid79Target := grid79

theorem example12_proved : Example12Target := example12

theorem grid55_noise_proved : Grid55NoiseTarget := grid55_noise

theorem grid79_noise_proved : Grid79NoiseTarget := grid79_noise

theorem example12_noise_proved : Example12NoiseTarget := example12_noise

theorem necessity_counterexample_proved : NecessityCounterexample := necessity_counterexample

#print axioms decode_proved
#print axioms unique_proved
#print axioms robust_proved
#print axioms sharp_proved
#print axioms grid55_proved
#print axioms grid79_proved
#print axioms example12_proved
#print axioms grid55_noise_proved
#print axioms grid79_noise_proved
#print axioms example12_noise_proved
#print axioms necessity_counterexample_proved
#print axioms demo79
#print axioms demo12

end XrayMath.Rounding
