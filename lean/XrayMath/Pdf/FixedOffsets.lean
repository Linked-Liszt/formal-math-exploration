import XrayMath.Pdf.FixedFrames
import XrayMath.Pdf.ReducedShells
import XrayMath.Pdf.CenteredRow

namespace XrayMath.Pdf
open Real
open scoped Classical
noncomputable section

theorem match_rectangle {b c : Cell} {v w : Plane} {R H X Y U V : ℝ}
    (F : ShellFrame b v R (reducedForm 0 H) X Y) (G : ShellFrame c w R (reducedForm 0 H) U V)
    (hx : cos X = cos U) (hy : cos Y = cos V) : MatchingCharacters b c v w := by
  rcases Angle.cos_eq_iff_coe_eq_or_eq_neg.mp hx with h | h <;>
    rcases Angle.cos_eq_iff_coe_eq_or_eq_neg.mp hy with k | k
  · exact F.match_angles G h k
  · obtain ⟨E⟩ := G.rectFrame
    exact F.match_angles E h (by simpa only [Angle.coe_neg] using k)
  · obtain ⟨E⟩ := G.inverseFrame
    obtain ⟨D⟩ := E.rectFrame
    exact F.match_angles D (by simpa only [Angle.coe_neg] using h) (by simpa using k)
  · obtain ⟨E⟩ := G.inverseFrame
    exact F.match_angles E (by simpa only [Angle.coe_neg] using h) (by simpa only [Angle.coe_neg] using k)

private theorem center_half_angle {X Y V : ℝ} (hX : cos X ≠ -1)
    (he : cos Y + cos (Y-X) = cos V + cos (V-X)) :
    (Y:Angle) = V ∨ (Y:Angle) = ((X-V : ℝ) : Angle) := by
  have hs (Z : ℝ) : cos Z + cos (Z-X) = 2*cos (Z-X/2)*cos (X/2) := by
    rw [cos_add_cos,show (Z+(Z-X))/2 = Z-X/2 by ring,show (Z-(Z-X))/2=X/2 by ring]
  have hn : cos (X/2) ≠ 0 := by
    intro h; apply hX
    have hh := cos_two_mul (X/2)
    rw [show 2*(X/2) = X by ring,h] at hh
    linarith
  rw [hs,hs] at he
  have hd := Angle.cos_eq_iff_coe_eq_or_eq_neg.mp (mul_left_cancel₀ two_ne_zero (mul_right_cancel₀ hn he))
  rcases hd with h | h
  · left; simpa only [Angle.coe_sub,sub_left_inj] using h
  · right
    calc (Y:Angle) = ((Y-X/2+X/2 : ℝ) : Angle) := by rw [sub_add_cancel]
         _ = -((V-X/2 : ℝ) : Angle) + ((X/2:ℝ) : Angle) := by rw [Angle.coe_add,h]
         _ = ((X-V:ℝ) : Angle) := by rw [← Angle.coe_neg,← Angle.coe_add]; congr 1; ring

private theorem center_pi_match {b c : Cell} {v w : Plane} {R H Y V : ℝ}
    (F : ShellFrame b v R (reducedForm 1 H) π Y) (G : ShellFrame c w R (reducedForm 1 H) π V)
    (he : cos (2*Y) = cos (2*V)) : MatchingCharacters b c v w := by
  have hd := Angle.cos_eq_iff_coe_eq_or_eq_neg.mp he
  have dbl (x : ℝ) : ((2*x : ℝ) : Angle) = (2:ℕ) • (x:Angle) := by rw [two_mul,Angle.coe_add,two_nsmul]
  rw [dbl,dbl] at hd
  obtain ⟨T,E,h⟩ : ∃ T, Nonempty (ShellFrame c w R (reducedForm 1 H) π T) ∧
      (2:ℕ) • (Y:Angle) = 2 • (T:Angle) := by
    rcases hd with h | h
    · exact ⟨V,⟨G⟩,h⟩
    · obtain ⟨D⟩ := G.inverseFrame
      exact ⟨-V,⟨D.rephase (U := π) (V := -V) (by simp) rfl⟩,by simpa [two_nsmul,two_mul] using h⟩
  obtain ⟨D⟩ := E
  rcases Angle.two_nsmul_eq_iff.mp h with h | h
  · exact F.match_angles D rfl h
  · obtain ⟨E⟩ := D.reflectFrame
    obtain ⟨E'⟩ := E.inverseFrame
    exact F.match_angles E' (by simp) (by simpa [Angle.sub_coe_pi_eq_add_coe_pi] using h)

theorem match_unequal_sides {b c : Cell} {v w : Plane} {R B H X Y U V : ℝ}
    (F : ShellFrame b v R (reducedForm B H) X Y) (G : ShellFrame c w R (reducedForm B H) U V)
    (hR : 0 < R) (hB : 0 ≤ B) (hB' : B ≤ 1) (hH : 1 < H)
    (he : ∀ t, weight b v t = weight c w t) : MatchingCharacters b c v w := by
  have h := frame_weights_eq F G hR he one_pos
  rw [fixed_first hB hB' hH,fixed_first hB hB' hH] at h
  obtain ⟨V',⟨G'⟩⟩ := G.align_first (show cos X = cos U by linarith)
  have off (t : ℝ) (ht : 0<t) := off_eq_of_cos hB hB' hH.le (rfl : cos X=cos X)
    (frame_weights_eq F G' hR he ht)
  have hh := off H (by linarith)
  rw [fixedOff_at_height hB hB' hH.le,fixedOff_at_height hB hB' hH.le] at hh
  rcases eq_or_lt_of_le hB' with rfl | hb
  · simp only [ite_true] at hh
    by_cases hx : cos X = -1
    · let F' := F.rephase (angle_pi_of_extinct hx) (rfl : (Y:Angle) = Y)
      let G'' := G'.rephase (angle_pi_of_extinct hx) (rfl : (V':Angle) = V')
      have hH' : 0 < H-1/4 := by linarith
      have eqw := frame_weights_eq F' G'' hR he (show 0 < 4*(H-1/4) by positivity)
      have hQ : reducedForm 1 H = centeredForm 1 (H-1/4) := by
        funext z; simp only [reducedForm,gramForm,centeredForm]; ring
      rw [hQ] at eqw
      exact center_pi_match F' G'' (centered_even_shell one_pos hH' eqw)
    · rcases center_half_angle hx (show cos Y+cos (Y-X)=cos V'+cos (V'-X) by linarith) with h | h
      · exact F.match_angles G' rfl h
      · obtain ⟨D⟩ := G'.reflectFrame
        exact F.match_angles D rfl h
  · rw [if_neg hb.ne,if_neg hb.ne] at hh
    have hy : cos Y = cos V' := by linarith
    rcases eq_or_lt_of_le hB with h | h
    · subst B; exact match_rectangle F G' rfl hy
    · have hd := off (H+1-B) (by linarith)
      rw [fixed_diagonal h hb hH.le,fixed_diagonal h hb hH.le] at hd
      exact F.match_three G' rfl hy (by linarith)

theorem unordered_of_sum_product {x y u v : ℝ} (hs : x+y = u+v) (hp : x*y=u*v) :
    x=u ∧ y=v ∨ x=v ∧ y=u := by
  have h : (x-u)*(x-v) = 0 := by linear_combination x*hs-hp
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl ⟨by linarith,by linarith⟩
  · exact Or.inr ⟨by linarith,by linarith⟩

theorem match_equal_sides {b c : Cell} {v w : Plane} {R B X Y U V : ℝ}
    (F : ShellFrame b v R (reducedForm B 1) X Y) (G : ShellFrame c w R (reducedForm B 1) U V)
    (hR : 0 < R) (hB : 0 ≤ B) (hB' : B < 1)
    (he : ∀ t, weight b v t = weight c w t) : MatchingCharacters b c v w := by
  have h₁ := frame_weights_eq F G hR he one_pos
  rw [equal_first hB hB'.le,equal_first hB hB'.le,if_neg hB'.ne,if_neg hB'.ne] at h₁
  have h₂ := frame_weights_eq F G hR he (show 0 < 2-B by linarith)
  have h₃ := frame_weights_eq F G hR he (show 0 < 2+B by linarith)
  rw [(equal_diagonals hB hB' X Y).1,(equal_diagonals hB hB' U V).1] at h₂
  rw [(equal_diagonals hB hB' X Y).2,(equal_diagonals hB hB' U V).2] at h₃
  have hp : cos X*cos Y=cos U*cos V := by
    by_cases hb : B=0
    · rw [if_pos hb,if_pos hb] at h₂
      rw [cos_sub,cos_add,cos_sub,cos_add] at h₂; linarith
    · rw [if_neg hb,if_neg hb] at h₂ h₃
      rw [cos_sub,cos_sub] at h₂
      rw [cos_add,cos_add] at h₃; linarith
  obtain ⟨U',V',⟨E⟩,hx,hy⟩ : ∃ U' V', Nonempty (ShellFrame c w R (reducedForm B 1) U' V') ∧
      cos X=cos U' ∧ cos Y=cos V' := by
    rcases unordered_of_sum_product (show cos X+cos Y=cos U+cos V by linarith) hp with
      ⟨h,k⟩ | ⟨h,k⟩
    · exact ⟨U,V,⟨G⟩,h,k⟩
    · exact ⟨V,U,G.swapFrame,h,k⟩
  by_cases hb : B=0
  · subst B; exact match_rectangle F E hx hy
  · have hd := frame_weights_eq F E hR he (show 0 < 2-B by linarith)
    rw [(equal_diagonals hB hB' X Y).1,(equal_diagonals hB hB' U' V').1,if_neg hb,if_neg hb] at hd
    exact F.match_three E hx hy (by linarith)

#print axioms match_unequal_sides
#print axioms match_equal_sides
end
end XrayMath.Pdf
