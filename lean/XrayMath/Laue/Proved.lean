import XrayMath.Laue.Converse
import XrayMath.Laue.Rational
import XrayMath.Laue.Energy

namespace XrayMath.Laue

theorem frame_identifiability : FrameTarget := frame_result
theorem frame_necessity : ConverseTarget := converse_result
theorem solution_dimension : DimensionTarget := dimension_result
theorem rational_four_spots : RationalFrameTarget := rational_result
theorem cubic_rotation : CubicTarget := cubic_result
theorem harmonic_scales : HarmonicTarget := harmonic_result
theorem scale_window : WindowTarget := window_result

#print axioms frame_identifiability
#print axioms frame_necessity
#print axioms solution_dimension
#print axioms exists_adapted
#print axioms rational_four_spots
#print axioms cubic_rotation
#print axioms harmonic_scales
#print axioms scale_window
#print axioms similarity_iff_explains_frame
#print axioms index_divisors
#print axioms integer_order
#print axioms admissible_orders
#print axioms sharp_window

end XrayMath.Laue
