import XrayMath.Pdf.Hexagonal
import XrayMath.Pdf.ShapeAssembly

namespace XrayMath.Pdf

/-- Once the reciprocal cells are isometric, equal finite shell weights recover
the character. Offsets of order one and two are included. -/
theorem matching_of_latticeMatch {b c : Cell} {v w : Plane} (hm : LatticeMatch b c)
    (he : ∀ t, weight b v t = weight c w t) : MatchingCharacters b c v w := by
  obtain ⟨R,B,H,X,Y,U,V,hR,hB,hB',hH,⟨F⟩,⟨G⟩⟩ := reduced_common_frames (v := v) (w := w) hm
  rcases eq_or_lt_of_le hH with h | h
  · subst H
    rcases eq_or_lt_of_le hB' with h | h
    · subst B; exact match_hexagonal F G hR he
    · exact match_equal_sides F G hR hB h he
  · exact match_unequal_sides F G hR hB hB' h he

theorem reciprocalRigidity_proved : ReciprocalRigidity :=
  fun b c v w hv hw ha he => matching_of_latticeMatch (match_first_shapes b c v w hv hw ha he) he

#print axioms matching_of_latticeMatch
#print axioms reciprocalRigidity_proved
end XrayMath.Pdf
