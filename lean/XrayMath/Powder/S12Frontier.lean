import XrayMath.Powder.S12
import XrayMath.Powder.Shells12
import XrayMath.Powder.AmbientShells

namespace XrayMath.Powder
open ShellCertificate Shells12

/-- A superlattice witness off its distinguished line modulo three. -/
def s12OffLine (f : Form) (n : ℤ) : Prop :=
  ∃ u v w : ℤ, f.eval u v w=n ∧ ¬(3 ∣ v ∧ 3 ∣ w)

private theorem planeA (u v w n : ℤ) (he : SuperA.eval u v w=n) (hd : 3 ∣ u+v-w) :
    Represents s12a n := by
  obtain ⟨j,hj⟩ := hd
  rw [← he,show u=3*j-v+w by omega]
  exact ⟨j-v+w,-w,-j,by unfold s12a tern SuperA Form.eval; ring⟩

private theorem planeB (u v w n : ℤ) (he : SuperB.eval u v w=n) (hd : 3 ∣ u-v-w) :
    Represents s12b n := by
  obtain ⟨j,hj⟩ := hd
  rw [← he,show u=3*j+v+w by omega]
  exact ⟨w+j,v+j,j,by unfold s12b tern SuperB Form.eval; ring⟩

theorem s12_unit_planes_proved (n : ℤ) (hn : n%3=1) :
    (Represents s12a n ↔ s12OffLine SuperA n) ∧ (Represents s12b n ↔ s12OffLine SuperB n) := by
  have castn : (n:ZMod 3)=1 := (ZMod.intCast_eq_intCast_iff _ 1 3).mpr hn
  have off (f : Form) (u v w : ℤ) (h : f.eval u v w=n)
      (ht : ∀ i : ZMod 3, f.eval i 0 0=1 → i≠0) (hd : 3 ∣ u+v-w ∨ 3 ∣ u-v-w) :
      ¬(3 ∣ v ∧ 3 ∣ w) := by
    rintro ⟨hv,hw⟩
    have hu : 3 ∣ u := by omega
    have he : f.eval (u:ZMod 3) v w=1 := by rw [← cast_eval,h,castn]
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hv,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hw] at he
    exact ht _ he ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hu)
  constructor
  · constructor
    · rintro ⟨x,y,z,rfl⟩
      have he : SuperA.eval (x-2*z) (-x-y-z) (-y)=s12a x y z := by unfold SuperA Form.eval s12a tern; ring
      exact ⟨_,_,_,he,off _ _ _ _ he (by decide) (.inl (by omega))⟩
    · rintro ⟨u,v,w,h,hd⟩
      have he : SuperA.eval (u:ZMod 3) v w=1 := by rw [← cast_eval,h,castn]
      have ht : ∀ i j k : ZMod 3, SuperA.eval i j k=1 → ¬(j=0 ∧ k=0) →
          i+j-k=0 ∨ -i+j-k=0 ∨ i+(k-j)-k=0 ∨ -i+(k-j)-k=0 := by decide
      rcases ht u v w he (by simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hd) with c|c|c|c
      · exact planeA _ _ _ _ h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using c))
      · apply planeA (-u) v w n (by rw [← h]; unfold SuperA Form.eval; ring)
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using c)
      · apply planeA u (w-v) w n (by rw [← h]; unfold SuperA Form.eval; ring)
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using c)
      · apply planeA (-u) (w-v) w n (by rw [← h]; unfold SuperA Form.eval; ring)
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using c)
  · constructor
    · rintro ⟨x,y,z,rfl⟩
      have he : SuperB.eval (x+y+z) (y-z) (x-z)=s12b x y z := by unfold SuperB Form.eval s12b tern; ring
      exact ⟨_,_,_,he,off _ _ _ _ he (by decide) (.inr (by omega))⟩
    · rintro ⟨u,v,w,h,hd⟩
      have he : SuperB.eval (u:ZMod 3) v w=1 := by rw [← cast_eval,h,castn]
      have ht : ∀ i j k : ZMod 3, SuperB.eval i j k=1 → ¬(j=0 ∧ k=0) →
          i-j-k=0 ∨ (k-i)-j-k=0 ∨ i-(k-j)-k=0 ∨ (k-i)-(k-j)-k=0 := by decide
      rcases ht u v w he (by simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hd) with c|c|c|c
      · exact planeB _ _ _ _ h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using c))
      · apply planeB (w-u) v w n (by rw [← h]; unfold SuperB Form.eval; ring)
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using c)
      · apply planeB u (w-v) w n (by rw [← h]; unfold SuperB Form.eval; ring)
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using c)
      · apply planeB (w-u) (w-v) w n (by rw [← h]; unfold SuperB Form.eval; ring)
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using c)

theorem s12_super_units_proved (n : ℤ) (hp : 0<n) (hu : n%3=1) :
    Represents SuperA.eval n ∧ Represents SuperB.eval n := by
  have hk : (RegularCovers.K.eval : ℤ → ℤ → ℤ → ℤ)=eisensteinTernary := eisenstein_eval
  have regular (t : ℤ) (ht : 0<t) (hr : t%9=3) : Represents RegularCovers.K.eval t := by
    rw [hk]
    let r := t.toNat
    have he : (r:ℤ)=t := by dsimp [r]; omega
    simpa only [pow_zero,one_mul,he] using (eisenstein_regular_proved r (by omega) 0).mpr (by omega)
  have divide (f : Form) (x y z : ℤ) (h : f.eval x y z=1*(3*n))
      (ht : ∀ i j k : ZMod 3, f.eval i j k=0 → i=0 ∧ j=0) : 3 ∣ x ∧ 3 ∣ y := by
    have he : f.eval (x:ZMod 3) y z=0 := by rw [← cast_eval,h]; simp [show (3:ZMod 3)=0 by decide]
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using ht x y z he
  constructor
  · obtain ⟨x,y,z,h⟩ := RegularCovers.toA (3*n) (regular _ (by omega) (by omega))
    obtain ⟨⟨v,rfl⟩,⟨w,rfl⟩⟩ := divide _ x y z h (by decide)
    refine ⟨z,v,w,?_⟩
    norm_num [RegularCovers.A,SuperA,Form.eval] at h ⊢
    nlinarith only [h]
  · obtain ⟨x,y,z,h⟩ := RegularCovers.toB (3*n) (regular _ (by omega) (by omega))
    obtain ⟨⟨v,rfl⟩,⟨w,rfl⟩⟩ := divide _ x y z h (by decide)
    refine ⟨z-w,v,w,?_⟩
    norm_num [RegularCovers.B,SuperB,Form.eval] at h ⊢
    nlinarith only [h]

theorem s12_unit_shells_proved (n : ℤ) (hp : 0<n) (hu : n%3=1)
    (hd : n%16=0 ∨ n%16=4 ∨ 25 ∣ n ∨ 49 ∣ n) : Represents s12a n ∧ Represents s12b n := by
  have families (m : ℤ) (hm : 0 < m) (h3 : m%3=1) : Family AClasses m ∧ Family BClasses m := by
    obtain ⟨ha,hb⟩ := s12_super_units_proved m hm h3
    exact ⟨AFamily m h3 (by simpa using ha),BFamily m h3 (by simpa using hb)⟩
  rcases (show (n%16=0 ∨ n%16=4) ∨ 25 ∣ n ∨ 49 ∣ n by tauto) with h|⟨m,rfl⟩|⟨m,rfl⟩
  · obtain ⟨ha,hb⟩ := families n hp hu
    exact one_mul n ▸ And.intro (ADyadic n (by simp; omega) ha) (BDyadic n (by simp; omega) hb)
  · obtain ⟨ha,hb⟩ := families m (by omega) (by omega)
    exact ⟨AScale25 m ha,BScale25 m hb⟩
  · obtain ⟨ha,hb⟩ := families m (by omega) (by omega)
    exact ⟨AScale49 m ha,BScale49 m hb⟩

#print axioms s12_unit_planes_proved
#print axioms s12_super_units_proved
#print axioms s12_unit_shells_proved
end XrayMath.Powder
