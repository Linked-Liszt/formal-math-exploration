import XrayMath.Powder.SmallDiscriminant
import XrayMath.Powder.MordellAux

namespace XrayMath.Powder

open scoped NumberTheorySymbols
open Mordell

/-- Mordell's construction, in half-integral convention. -/
private theorem construct (m a u v A h : ℤ) (hm : 0 < m) (ha : 0 < a)
    (hu : 4*m*u = A^2+a) (hv : a*v = m*h^2+3) :
    Represents eisensteinTernary m := by
  apply (smallDiscriminant_proved u v m 0 A h m ?_ ⟨0,0,1,by simp [tern]⟩).1
  · linear_combination 2*v*hu + 2*hv
  · intro x y z
    have id : 4*m*a*tern u v m 0 A h x y z =
        a*(2*m*z+A*x)^2+(a*x+2*m*h*y)^2+12*m*y^2 := by
      unfold tern
      linear_combination a*x^2*hu + 4*m*y^2*hv
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*m*a by positivity)
    rw [id]; positivity

private theorem unit_shell (m : ℕ) (hm : 0 < m) (h3 : m%3 ≠ 0) :
    Represents eisensteinTernary m := by
  let r : ℤ := 8*(m:ℤ)^2-1
  have hr : r % 3 = 1 := by
    obtain h | h : (m:ℤ)%3 = 1 ∨ (m:ℤ)%3 = 2 := by omega
    all_goals dsimp [r]; rw [Int.sub_emod, Int.mul_emod, pow_two, Int.mul_emod (m:ℤ), h]; norm_num
  have hc : IsCoprime r (3*(4*(m:ℤ))) := by
    apply IsCoprime.mul_right
    · exact ⟨1,-(r/3),by omega⟩
    · exact ⟨-1,2*m,by dsimp [r]; ring⟩
  obtain ⟨p,hp,hpr,k,hk⟩ := ap (3*(4*m)) (m+3) r (by omega) (by exact_mod_cast hc)
  push_cast at hk
  have hpo := hpr.odd_of_ne_two (by omega)
  have h4 : (4*(m:ℤ)) ∣ (p:ℤ)+1 := ⟨2*m+3*k,by rw [hk]; dsimp [r]; ring⟩
  have h7 : p % 12 = 7 := by
    obtain ⟨j,hj⟩ := h4
    have hmod : (p:ℤ) % 3 = 1 := by
      rw [hk, show (3*(4*(m:ℤ)))*k = 3*(4*m*k) by ring]; simpa using hr
    have hfour : (p:ℤ)+1=4*(m*j) := by linarith only [hj]
    omega
  have hj : J((-3:ℤ)*m | p) = 1 := by
    rw [jacobiSym.mul_left, symbol_at_minus_one m p hm hpo h4, mul_one,
      jacobiSym.mod_right (-3) hpo]
    change J(-3 | p%12) = 1
    rw [h7]; norm_num
  obtain ⟨h,v,hv⟩ := root_of_symbol m p 3 hm (by omega) hpr hj
  obtain ⟨u,hu⟩ := h4
  exact construct m p u v 1 h (by omega) (by omega) (by linarith) (by linarith)

private theorem ramified_shell (t : ℕ) (ht : t%3 = 1) :
    Represents eisensteinTernary (3*(t:ℤ)) := by
  let r := 4*t-3
  have hr : (r:ℤ) = 4*(t:ℤ)-3 := by dsimp [r]; omega
  have hro : Odd r := Nat.odd_iff.mpr (by omega)
  have hu : IsCoprime (r:ℤ) (4*(t:ℤ)) := by
    -- r = 1 mod 3 and 4t-r = 3.
    refine ⟨1+r/3, -((r:ℤ)/3), ?_⟩
    rw [hr]; ring_nf; omega
  obtain ⟨p,hp,hpr,k,hk⟩ := ap (4*t) (t+3) r (by omega) (by exact_mod_cast hu)
  push_cast at hk
  have hpo := hpr.odd_of_ne_two (by omega)
  have hj : J(-(t:ℤ) | p) = 1 := by
    rw [jacobi_period hpo hro (by
      simp only [Int.natAbs_neg,Int.natAbs_natCast]
      exact ⟨k,by rw [hk]; ring⟩)]
    calc
      _ = J(4*(-(t:ℤ)) | r) := by rw [jacobiSym.mul_left, jacobiSym.at_four hro, one_mul]
      _ = J(-3 | r) := jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr ⟨1,by linarith only [hr]⟩)
      _ = 1 := by
        rw [jacobiSym.mod_right (-3) hro]
        change J(-3 | r%12) = 1
        rw [show r%12=1 by omega]; simp
  obtain ⟨h,v,hv⟩ := root_of_symbol t p 1 (by omega) (by omega) hpr (by simpa using hj)
  apply construct _ (3*p) (k+1) v 3 h (by omega) (by omega)
  · rw [hk,hr]; ring
  · linear_combination -3*hv

private theorem nine_shell (m : ℤ) : Represents eisensteinTernary (9*m) ↔
    Represents eisensteinTernary m := by
  constructor
  · rintro ⟨x,y,z,h⟩
    have hx : (3:ℤ) ∣ x ∧ 3 ∣ y ∧ 3 ∣ z := by
      have htest : ∀ i j k : ZMod 9,
          i^2-i*j+j^2+k^2=0 → i.val%3=0 ∧ j.val%3=0 ∧ k.val%3=0 := by decide +kernel
      have h0 : (x:ZMod 9)^2-x*y+y^2+z^2=0 := by
        have hh := congrArg (fun e : ℤ => (e:ZMod 9)) h
        simpa [eisensteinTernary, show (9:ZMod 9)=0 by decide] using hh
      have ht := htest x y z h0
      have hx := ZMod.val_intCast (n:=9) x
      have hy := ZMod.val_intCast (n:=9) y
      have hz := ZMod.val_intCast (n:=9) z
      omega
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩⟩ := hx
    exact ⟨u,v,w,by unfold eisensteinTernary at *; nlinarith only [h]⟩
  · rintro ⟨u,v,w,rfl⟩
    exact ⟨3*u,3*v,3*w,by unfold eisensteinTernary; ring⟩

private theorem forbidden (m : ℤ) (hm : m%9=6) : ¬ Represents eisensteinTernary m := by
  rintro ⟨x,y,z,h⟩
  have ht : ∀ i j k : ZMod 9, i^2-i*j+j^2+k^2 ≠ 6 := by decide +kernel
  apply ht x y z
  have hh := congrArg (fun e : ℤ => (e:ZMod 9)) h
  have he : (m:ZMod 9) = 6 := by
    exact (ZMod.intCast_eq_intCast_iff m 6 9).mpr hm
  simpa [eisensteinTernary, he] using hh

private theorem nonneg_shell {n : ℤ} (h : Represents eisensteinTernary n) : 0 ≤ n := by
  obtain ⟨x,y,z,rfl⟩ := h
  unfold eisensteinTernary
  nlinarith [sq_nonneg (x-y), sq_nonneg x, sq_nonneg y, sq_nonneg z]

/-- After stripping factors of nine, the single forbidden positive residue is six. -/
theorem eisenstein_regular_proved (r : ℕ) (hr : r%9 ≠ 0) (j : ℕ) :
    Represents eisensteinTernary (9^j*(r:ℤ)) ↔ r%9 ≠ 6 := by
  induction j with
  | zero =>
    simp only [pow_zero,one_mul]
    constructor
    · intro h he; exact forbidden _ (by omega) h
    · intro he
      by_cases h3 : r%3=0
      · have h : (r:ℤ) = 3*(r/3:ℕ) := by omega
        rw [h]; exact ramified_shell _ (by omega)
      · exact unit_shell _ (by omega) h3
  | succ j ih => rwa [pow_succ',mul_assoc,nine_shell]

/-- Positive multipliers congruent modulo three and prime to three have
identical effects on the support of the Eisenstein ternary. -/
theorem eisenstein_multipliers_proved (a b : ℕ) (ha : a%3 ≠ 0) (hb : a%3 = b%3) (m : ℤ) :
    Represents eisensteinTernary (a*m) ↔ Represents eisensteinTernary (b*m) := by
  have ha' : 0 < (a:ℤ) := by omega
  have hb' : 0 < (b:ℤ) := by omega
  by_cases hneg : m < 0
  · exact iff_of_false (fun h => (mul_neg_of_pos_of_neg ha' hneg).not_ge (nonneg_shell h))
        (fun h => (mul_neg_of_pos_of_neg hb' hneg).not_ge (nonneg_shell h))
  lift m to ℕ using (by omega : 0 ≤ m)
  clear hneg
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hz : m=0
    · simp [hz]
    by_cases h9 : m%9=0
    · have he : (m:ℤ) = 9*(m/9:ℕ) := by omega
      rw [he, mul_left_comm (a:ℤ), mul_left_comm (b:ℤ), nine_shell, nine_shell]
      exact ih (m/9) (by omega)
    have residues (c : ℕ) (hc : c%3 ≠ 0) : (c*m)%9 ≠ 0 ∧
        ((c*m)%9 = 6 ↔ (c%3*(m%9))%9 = 6) := by
      have hm9 := Nat.mod_lt m (by decide : 0 < 9)
      have hc9 := Nat.mod_lt c (by decide : 0 < 9)
      have hc3 : c%3 = c%9%3 := by omega
      rw [Nat.mul_mod, hc3]
      interval_cases c%9 <;> interval_cases m%9 <;> norm_num at * <;> omega
    obtain ⟨ha9,hac⟩ := residues a ha
    obtain ⟨hb9,hbc⟩ := residues b (by omega)
    have h₁ := eisenstein_regular_proved _ ha9 0
    have h₂ := eisenstein_regular_proved _ hb9 0
    simpa only [pow_zero,one_mul,Nat.cast_mul] using
      h₁.trans ((not_congr (hac.trans (hb ▸ hbc.symm))).trans h₂.symm)

#print axioms eisenstein_regular_proved
#print axioms eisenstein_multipliers_proved
end XrayMath.Powder
