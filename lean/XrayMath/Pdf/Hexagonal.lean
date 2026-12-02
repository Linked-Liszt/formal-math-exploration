import XrayMath.Pdf.FixedOffsets

namespace XrayMath.Pdf
open Real
open scoped Classical
noncomputable section

/-- The six ordered differences of the equilateral triple give three antipodal pairs. -/
theorem hex_third (X Y : ℝ) : coordWeight (reducedForm 1 1) X Y 3 =
    2*(1+cos (X+Y))+2*(1+cos (Y-2*X))+2*(1+cos (2*Y-X)) := by
  rw [coordWeight_eval {(1,1),(-2,1),(-1,2)} (fun ⟨i,j⟩ hu he _ => by
    have h : i^2+i*j+j^2 = 3 := by
      exact_mod_cast (show (i:ℝ)^2+i*j+j^2 = 3 by simpa [gramForm] using he)
    change 0 < j ∨ j = 0 ∧ 0 < i at hu
    have hj0 : 0 ≤ j := by omega
    have hj : j ≤ 2 := by nlinarith [sq_nonneg (2*i+j),sq_nonneg (j-2)]
    have hi : -2 ≤ i := by nlinarith [sq_nonneg (2*j+i),sq_nonneg (i+2)]
    have hi' : i ≤ 2 := by nlinarith [sq_nonneg (2*j+i),sq_nonneg (i-2)]
    interval_cases i <;> interval_cases j <;> norm_num at h <;> norm_num)]
  norm_num [shellTerm,Upper,reducedForm,gramForm,pairMass,
    show -(2*X)+Y=Y-2*X by ring,show -X+2*Y=2*Y-X by ring,add_assoc]

private theorem hex_difference_sum (X Y : ℝ) :
    cos (X+Y)+cos (Y-2*X)+cos (2*Y-X) =
    2*(cos X*cos (Y-X)+cos (Y-X)*cos Y+cos Y*cos X) - (cos X+cos (Y-X)+cos Y) := by
  have pair (a b : ℝ) : cos (a+b)+cos (a-b) = 2*cos a*cos b := by rw [cos_add,cos_sub];ring
  have h₀ := pair Y X
  have h₁ := pair (Y-X) X
  have h₂ := pair Y (Y-X)
  rw [add_comm Y X] at h₀
  rw [sub_add_cancel,show Y-X-X=Y-2*X by ring] at h₁
  rw [show Y+(Y-X)=2*Y-X by ring,sub_sub_cancel] at h₂
  linarith

/-- For a zero-sum triple of angles the third elementary symmetric function of
the cosines is determined by the first two. -/
private theorem hex_cosine_relation (X Y : ℝ) :
    cos X^2+cos (Y-X)^2+cos Y^2 - 2*cos X*cos (Y-X)*cos Y = 1 := by
  have hX : sin X^2 = 1-cos X^2 := by linarith [sin_sq_add_cos_sq X]
  have hY : sin Y^2 = 1-cos Y^2 := by linarith [sin_sq_add_cos_sq Y]
  rw [cos_sub]; ring_nf
  rw [hX,hY];ring

private def HexTriple (c : Cell) (w : Plane) (R a b d : ℝ) : Prop :=
  ∃ U V, Nonempty (ShellFrame c w R (reducedForm 1 1) U V) ∧ cos U=a ∧ cos (V-U)=b ∧ cos V=d

private theorem HexTriple.ends {c : Cell} {w : Plane} {R a b d : ℝ}
    (h : HexTriple c w R a b d) : HexTriple c w R d b a := by
  obtain ⟨U,V,⟨E⟩,ha,hb,hd⟩ := h
  exact ⟨V,U,E.swapFrame,hd,by rw [← hb,show U-V=-(V-U) by ring,cos_neg],ha⟩

private theorem HexTriple.tail {c : Cell} {w : Plane} {R a b d : ℝ}
    (h : HexTriple c w R a b d) : HexTriple c w R a d b := by
  obtain ⟨U,V,⟨E⟩,ha,hb,hd⟩ := h
  exact ⟨U,U-V,E.reflectFrame,ha,by simpa using hd,
    by rw [← hb,show U-V=-(V-U) by ring,cos_neg]⟩

private theorem HexTriple.recover {c : Cell} {w : Plane} {R a b d x y z : ℝ}
    (T : HexTriple c w R a b d) (hs : x+y+z=a+b+d)
    (hp : x*y+y*z+z*x=a*b+b*d+d*a) (hr : x*y*z=a*b*d) : HexTriple c w R x y z := by
  have hroot : (x-a)*(x-b)*(x-d)=0 := by linear_combination x^2*hs-x*hp+hr
  have fixFirst {e f g : ℝ} (H : HexTriple c w R e f g)
      (h : x=e) (h₁ : x+y+z=e+f+g) (h₂ : x*y+y*z+z*x=e*f+f*g+g*e) :
      HexTriple c w R x y z := by
    subst e
    have hsum : y+z=f+g := by linarith
    rcases unordered_of_sum_product hsum (by linear_combination h₂-x*hsum) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact H
    · exact H.tail
  rcases mul_eq_zero.mp hroot with hab | hd
  · rcases mul_eq_zero.mp hab with ha | hb
    · exact fixFirst T (sub_eq_zero.mp ha) hs hp
    · exact fixFirst T.tail.ends (sub_eq_zero.mp hb) (by linarith) (by linarith)
  · exact fixFirst T.ends (sub_eq_zero.mp hd) (by linarith) (by linarith)

theorem match_hexagonal {b c : Cell} {v w : Plane} {R X Y U V : ℝ}
    (F : ShellFrame b v R (reducedForm 1 1) X Y) (G : ShellFrame c w R (reducedForm 1 1) U V)
    (hR : 0 < R) (he : ∀ t, weight b v t = weight c w t) : MatchingCharacters b c v w := by
  have h₁ := frame_weights_eq F G hR he one_pos
  rw [equal_first zero_le_one le_rfl,equal_first zero_le_one le_rfl] at h₁
  simp only [ite_true] at h₁
  have hs : cos X + cos (Y-X) + cos Y = cos U + cos (V-U) + cos V := by linarith
  have h₃ := frame_weights_eq F G hR he (show (0:ℝ)<3 by norm_num)
  rw [hex_third,hex_third] at h₃
  have hp : cos X*cos (Y-X)+cos (Y-X)*cos Y+cos Y*cos X =
      cos U*cos (V-U)+cos (V-U)*cos V+cos V*cos U := by
    linarith [hex_difference_sum X Y,hex_difference_sum U V]
  have hr : cos X*cos (Y-X)*cos Y = cos U*cos (V-U)*cos V := by
    have hsq := congrArg (· ^ 2) hs
    nlinarith only [hsq,hp,hex_cosine_relation X Y,hex_cosine_relation U V]
  have T : HexTriple c w R (cos U) (cos (V-U)) (cos V) := ⟨U,V,⟨G⟩,rfl,rfl,rfl⟩
  obtain ⟨U',V',⟨D⟩,ha,hb,hc⟩ := T.recover hs hp hr
  exact F.match_three D ha.symm hc.symm hb.symm

#print axioms hex_third
#print axioms match_hexagonal
end
end XrayMath.Pdf
