import XrayMath.Powder.S12Frontier

namespace XrayMath.Powder
open Shells12 ShellCertificate

def normSeven (v w : ℤ) := v^2-v*w+2*w^2
def normFour (v w : ℤ) := v^2+4*w^2

/-- A square plus three times a norm from the integers of Q(sqrt(-7)). -/
def s12BinaryA (n : ℤ) : Prop :=
  ∃ u v w : ℤ, n=u^2+3*normSeven v w ∧ ¬3 ∣ normSeven v w

/-- In the Gaussian binary form the parity conditions recover integral
superlattice coordinates after completing two squares. -/
def s12BinaryB (n : ℤ) : Prop :=
  ∃ u v w : ℤ, 4*n=u^2+3*normFour v w ∧ 2 ∣ u+w ∧ 2 ∣ v+w ∧ ¬3 ∣ normFour v w

private theorem seven_at_three (v w : ℤ) : 3 ∣ normSeven v w ↔ 3 ∣ v ∧ 3 ∣ w := by
  have ht : ∀ a b : ZMod 3, a^2-a*b+2*b^2=0 ↔ a=0 ∧ b=0 := by decide
  have cv (t : ℤ) : (3 ∣ t) ↔ (t:ZMod 3)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd t 3).symm
  rw [cv,cv,cv]
  simpa [normSeven] using ht v w

private theorem four_at_three (v w : ℤ) : 3 ∣ normFour (2*v-w) w ↔ 3 ∣ v ∧ 3 ∣ w := by
  have ht : ∀ a b : ZMod 3, (2*a-b)^2+4*b^2=0 ↔ a=0 ∧ b=0 := by decide
  have cv (t : ℤ) : (3 ∣ t) ↔ (t:ZMod 3)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd t 3).symm
  rw [cv,cv,cv]
  simpa [normFour] using ht v w

theorem s12_binary_units_proved (n : ℤ) (hn : n%3=1) :
    (Represents s12a n ↔ s12BinaryA n) ∧ (Represents s12b n ↔ s12BinaryB n) := by
  obtain ⟨ha,hb⟩ := s12_unit_planes_proved n hn
  rw [ha,hb]
  constructor
  · constructor
    · rintro ⟨u,v,w,rfl,hd⟩
      exact ⟨u,v,w,by unfold SuperA Form.eval normSeven; ring,fun h => hd ((seven_at_three v w).mp h)⟩
    · rintro ⟨u,v,w,rfl,hd⟩
      exact ⟨u,v,w,by unfold SuperA Form.eval normSeven; ring,fun h => hd ((seven_at_three v w).mpr h)⟩
  · constructor
    · rintro ⟨u,v,w,rfl,hd⟩
      exact ⟨2*u-w,2*v-w,w,by unfold SuperB Form.eval normFour; ring,by omega,by omega,
        fun h => hd ((four_at_three v w).mp h)⟩
    · rintro ⟨U,V,w,h,⟨u,hu⟩,⟨v,hv⟩,hd⟩
      have hU : U=2*u-w := by omega
      have hV : V=2*v-w := by omega
      subst U V
      refine ⟨u,v,w,?_,fun he => hd ((four_at_three v w).mpr he)⟩
      norm_num [normFour,SuperB,Form.eval] at h ⊢
      nlinarith only [h]

private theorem small_unit (n : ℤ) (hn : n≤1) (hu : n%3=1) :
    ¬Represents s12a n ∧ ¬Represents s12b n := by
  have kill (v w s a : ℤ) (ha : 12≤a) (h : s^2+3*(2*v-w)^2+a*w^2=4*n) :
      3 ∣ v ∧ 3 ∣ w := by
    have hw : w=0 := by
      by_contra hw
      have hw2 : 1≤w^2 := by have := sq_pos_of_ne_zero hw; omega
      nlinarith only [sq_nonneg s,sq_nonneg (2*v-w),h,hn,ha,hw2,mul_nonneg (by omega : 0≤a-12) (sq_nonneg w)]
    subst w
    have hv : v=0 := by
      by_contra hv
      have hv2 : 1≤v^2 := by have := sq_pos_of_ne_zero hv; omega
      nlinarith only [h,hn,hv2,sq_nonneg s]
    simp [hv]
  obtain ⟨ha,hb⟩ := s12_unit_planes_proved n hu
  rw [ha,hb]
  constructor
  · rintro ⟨u,v,w,h,hd⟩
    apply hd (kill v w (2*u) 21 (by decide) ?_)
    rw [← h]; unfold SuperA Form.eval; ring
  · rintro ⟨u,v,w,h,hd⟩
    apply hd (kill v w (2*u-w) 12 (by decide) ?_)
    rw [← h]; unfold SuperB Form.eval; ring

private theorem excluded (n : ℤ) (hn : n%3=2) : ¬Represents s12a n ∧ ¬Represents s12b n := by
  have no (f : Form) (ht : ∀ i j k : ZMod 3, f.eval i j k≠2) : ¬Represents f.eval n := by
    rintro ⟨x,y,z,h⟩
    apply ht x y z; rw [← cast_eval,h]
    exact (ZMod.intCast_eq_intCast_iff _ 2 3).mpr hn
  exact ⟨no A (by decide),no B (by decide)⟩

/-- The sole missing lemma concerns simultaneous binary norm shells in an
explicit subset of the positive integers. -/
theorem s12_sameLines_of_binary_agreement
    (binary_agreement : ∀ n : ℤ, 1<n → n%3=1 → n%16≠0 → n%16≠4 →
      ¬25 ∣ n → ¬49 ∣ n → (s12BinaryA n ↔ s12BinaryB n)) : SameLines s12a s12b := by
  intro n
  by_cases h0 : 3 ∣ n
  · exact s12_sameLines_mul3_proved n h0
  by_cases h2 : n%3=2
  · obtain ⟨a,b⟩ := excluded n h2; exact iff_of_false a b
  have hu : n%3=1 := by omega
  by_cases hp : 1<n
  · by_cases hc : n%16=0 ∨ n%16=4 ∨ 25 ∣ n ∨ 49 ∣ n
    · obtain ⟨a,b⟩ := s12_unit_shells_proved n (by omega) hu hc
      exact iff_of_true a b
    · push Not at hc
      obtain ⟨a,b⟩ := s12_binary_units_proved n hu
      exact a.trans ((binary_agreement n hp hu hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).trans b.symm)
  · obtain ⟨a,b⟩ := small_unit n (by omega) hu
    exact iff_of_false a b

#print axioms s12_binary_units_proved
#print axioms s12_sameLines_of_binary_agreement
end XrayMath.Powder
