import XrayMath.Powder.Targets2
import XrayMath.Powder.RegularCovers
import XrayMath.Powder.EisensteinRegular

namespace XrayMath.Powder

private def aux (b x y z : ℤ) := x^2-x*y+2*y^2+3*z^2+3*b*y*z

private theorem aux_mod3 (b x y z : ℤ) :
    ((aux b x y z : ℤ) : ZMod 3) = x^2-x*y+2*y^2 := by
  simp [aux, show (3 : ZMod 3) = 0 by decide]

private theorem aux_plane (b m : ℤ) :
    (∃ j w k : ℤ, aux b (w+3*j) w k=m) ↔ Represents (aux b) m ∧ m%3≠1 := by
  constructor
  · rintro ⟨j,w,k,rfl⟩
    refine ⟨⟨_,_,_,rfl⟩,fun he => ?_⟩
    have h := (ZMod.intCast_eq_intCast_iff _ 1 3).mpr he
    rw [aux_mod3] at h
    push_cast at h
    have hb : ∀ v : ZMod 3, v^2-v*v+2*v^2 ≠ 1 := by decide
    exact hb w (by simpa [show (3 : ZMod 3)=0 by decide] using h)
  · rintro ⟨⟨v,w,k,rfl⟩,hc⟩
    have ht : ∀ v w : ZMod 3, v^2-v*w+2*w^2 ≠ 1 → v=w ∨ v=0 := by decide
    have h : (v:ZMod 3) = w ∨ (v:ZMod 3) = 0 := ht v w (by
      rw [← aux_mod3 b v w k]
      intro he; exact hc ((ZMod.intCast_eq_intCast_iff _ 1 3).mp (by simpa using he)))
    rcases h with he | he
    · obtain ⟨j,hj⟩ := ((ZMod.intCast_eq_intCast_iff v w 3).mp he).symm.dvd
      exact ⟨j,w,k,by rw [show w+3*j=v by omega]⟩
    · obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v 3).mp he
      refine ⟨-j,w,k,?_⟩
      rw [hj]; unfold aux; ring

private theorem a_plane (m : ℤ) : Represents s12a (3*m) ↔ Represents (aux 0) m ∧ m%3≠1 := by
  rw [← aux_plane]
  constructor
  · rintro ⟨x,y,z,h⟩
    have hh := congrArg (fun e : ℤ => (e : ZMod 3)) h
    have h₀ : ((x+z:ℤ):ZMod 3)^2=0 := by
      push_cast at *
      unfold s12a tern at hh
      push_cast at hh
      linear_combination (norm := (ring_nf; simp [show (3:ZMod 3)=0 by decide, show (6:ZMod 3)=0 by decide])) hh
    obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (sq_eq_zero_iff.mp h₀)
    have hx : x=3*j-z := by omega
    refine ⟨-j,-y,j-z,?_⟩
    rw [hx] at h
    unfold s12a tern at h
    unfold aux
    nlinarith only [h]
  · rintro ⟨j,w,k,rfl⟩
    exact ⟨k-2*j,-w,-k-j,by unfold s12a tern aux; ring⟩

private theorem b_plane (m : ℤ) : Represents s12b (3*m) ↔ Represents (aux (-1)) m ∧ m%3≠1 := by
  rw [← aux_plane]
  constructor
  · rintro ⟨x,y,z,h⟩
    have hh := congrArg (fun e : ℤ => (e : ZMod 3)) h
    have h₀ : ((y-x:ℤ):ZMod 3)^2=0 := by
      push_cast at *
      unfold s12b tern at hh
      push_cast at hh
      linear_combination (norm := (ring_nf; simp [show (3:ZMod 3)=0 by decide, show (6:ZMod 3)=0 by decide])) hh
    obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (sq_eq_zero_iff.mp h₀)
    have hy : y=x+3*j := by omega
    refine ⟨j,x-z,x+j,?_⟩
    rw [hy] at h
    unfold s12b tern at h
    unfold aux
    nlinarith only [h]
  · rintro ⟨j,w,k,rfl⟩
    exact ⟨k-j,k+2*j,k-j-w,by unfold s12b tern aux; ring⟩

open RegularCovers in
theorem s12_auxiliary_spectra_proved (m : ℤ) :
    (Represents A.eval m ↔ Represents eisensteinTernary (7*m)) ∧
    (Represents B.eval m ↔ Represents eisensteinTernary m) := by
  have hK (x y z : ℤ) : K.eval x y z = eisensteinTernary x y z := by
    unfold K ShellCertificate.Form.eval eisensteinTernary; ring
  constructor
  · constructor
    · rintro ⟨x,y,z,rfl⟩
      exact ⟨x-4*y-2*z,-x-3*y+2*z,-2*x+y-3*z,by unfold A ShellCertificate.Form.eval eisensteinTernary; ring⟩
    · intro h; exact one_mul m ▸ toA m (by simpa only [Represents,hK] using h)
  · constructor
    · rintro ⟨x,y,z,rfl⟩
      exact ⟨x-y+z,-y+2*z,-y,by unfold B ShellCertificate.Form.eval eisensteinTernary; ring⟩
    · intro h; exact one_mul m ▸ toB m (by simpa only [Represents,hK,one_mul] using h)

open RegularCovers in
theorem s12_multiple_core_proved (m : ℤ) :
    (Represents s12a (3*m) ↔ Represents eisensteinTernary (7*m) ∧ m%3≠1) ∧
    (Represents s12b (3*m) ↔ Represents eisensteinTernary m ∧ m%3≠1) := by
  have hA : (A.eval : ℤ → ℤ → ℤ → ℤ) = aux 0 := by
    funext x y z; unfold A ShellCertificate.Form.eval aux; ring
  have hB : (B.eval : ℤ → ℤ → ℤ → ℤ) = aux (-1) := by
    funext x y z; unfold B ShellCertificate.Form.eval aux; ring
  obtain ⟨ha,hb⟩ := s12_auxiliary_spectra_proved m
  rw [a_plane,b_plane,← hA,← hB,ha,hb]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- Equality on every shell divisible by three, including arbitrary powers of three. -/
theorem s12_sameLines_mul3_proved (n : ℤ) (hn : 3 ∣ n) : Represents s12a n ↔ Represents s12b n := by
  obtain ⟨m,rfl⟩ := hn
  obtain ⟨ha,hb⟩ := s12_multiple_core_proved m
  rw [ha,hb]
  exact and_congr_left fun _ => by simpa using eisenstein_multipliers_proved 7 1 (by decide) (by decide) m

#print axioms s12_auxiliary_spectra_proved
#print axioms s12_multiple_core_proved
#print axioms s12_sameLines_mul3_proved
end XrayMath.Powder
