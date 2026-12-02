import XrayMath.Floodlights.Slider

/-!
# Soundness of the three certificates
-/

open Real Set

namespace XrayMath.Floodlights

/-- A convex pentagon with one of the three certificates of `Statement.lean` is illuminated by
five vertex floodlights of aperture `π/5`. -/
theorem certificate_sound : CertificateSound := by
  intro V hV h
  have hα0 : (0 : ℝ) < π / 5 := by positivity
  rcases h with h | h | h
  · exact illuminable_of_small_angle hV hα0 pi_div_five_lt (by norm_num) tan_pi_div_five_gt.le h
  · exact illuminable_of_thin hα0 pi_div_five_lt (by norm_num) (by norm_num) thin_constant h
  · exact illuminable_of_slider hV hα0 pi_div_five_lt tan_pi_div_five_gt.le h

end XrayMath.Floodlights
