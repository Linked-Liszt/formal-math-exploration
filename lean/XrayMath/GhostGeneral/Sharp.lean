import XrayMath.GhostGeneral.Main

namespace XrayMath.GhostGeneral
open Polynomial
noncomputable section

private theorem exponential_room (h : ℕ) (base : 10 ≤ h) :
    6*(h+3)*(h+1)+4 ≤ 2^h ∧ 48*(h+1) ≤ 2^h := by
  induction h,base using Nat.le_induction with
  | base => decide
  | succ h h₁ ih =>
    rw [pow_succ]
    constructor <;> nlinarith [ih.1,ih.2]

private theorem square_log {m : ℕ} (hm : m ≠ 0) : Nat.log 2 (m^2) < 2*(Nat.log 2 m+1) := by
  apply Nat.log_lt_of_lt_pow (pow_ne_zero _ hm)
  rw [mul_comm,pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m) (by decide)

private theorem length_rectangle {A : ℚ[X]} {k u n : ℕ} (hu : 2*u ≤ k)
    (len : ∑ d ∈ Finset.range (k+1), (hankel (divided A k) k d).rank ≤ 2*n)
    (ranks : ∀ d ≤ k, min (min (d+1) (k-d+1)) (u+1) ≤ (hankel (divided A k) k d).rank) :
    (u+1)*(k+1-u) ≤ 2*n := by
  rw [← sum_ranks_rectangle k u hu]
  exact (Finset.sum_le_sum fun d hd => ranks d (by simpa using hd)).trans len

theorem sharp_proved : SharpTarget := by
  intro m hm D F G pair
  obtain ⟨k,A,kn,hn,fac,len⟩ := moment_length (by omega : 2 ≤ m) pair
  have mk := fac.1
  let h := Nat.log 2 m
  let s := (m+2)/3
  let r := s-h
  change r*(m+2-r) ≤ _
  have base : 10 ≤ h := Nat.le_log_of_pow_le (by decide) (by simpa using hm)
  have exp : 2^h ≤ m := Nat.pow_log_le_self _ (by omega)
  obtain ⟨room,linear⟩ := exponential_room h base
  have roomM := room.trans exp
  have linearM := linear.trans exp
  have thirds : m ≤ 3*s ∧ 3*s ≤ m+2 := by dsimp [s]; omega
  have rp : 1 ≤ r := by dsimp [r]; omega
  have rle : 3*r ≤ m := by dsimp [r]; omega
  by_cases short : k ≤ 2*m
  · have loss : binomialLoss k ≤ h+1 := by
      have := (binomialLoss_le k).trans (Nat.log_mono_right short)
      rwa [Nat.mul_comm 2 m,Nat.log_mul_base (by decide) (by omega)] at this
    have rect := length_rectangle (u:=r-1) (by omega) len (fun d dk => by
      have pos : 1 < (h:ℤ)+3 := by omega
      obtain ⟨a,J,sa,am,jk,lo,hi,rank⟩ := rank_at_tilt pos (by omega : 2 ≤ m) hn fac dk
      change s ≤ a at sa
      have budget := mul_le_mul_of_nonneg_left (show (binomialLoss k:ℤ) ≤ (h:ℤ)+1 by exact_mod_cast loss)
        (by omega : 0 ≤ (h:ℤ)+3)
      have left : r ≤ J+1 := by
        by_contra! bad
        have diff : (h:ℤ)+2 ≤ (a:ℤ)-J := by dsimp [r] at bad; omega
        nlinarith [mul_le_mul_of_nonneg_left diff (by omega : 0 ≤ (h:ℤ)+2)]
      have roomZ : 6*((h:ℤ)+3)*(h+1)+4 ≤ m := by exact_mod_cast roomM
      rw [mul_assoc] at roomZ
      have right : r ≤ k-J+1 := by dsimp [r]; omega
      omega)
    have eq : r-1+1=r := by omega
    rw [eq] at rect
    exact (Nat.mul_le_mul_left r (by omega)).trans rect
  · by_cases middle : k ≤ m^2
    · have loss := ((binomialLoss_le k).trans (Nat.log_mono_right middle)).trans_lt (square_log (by omega))
      change binomialLoss k < 2*(h+1) at loss
      let u := m/4
      have quarter : 4*u ≤ m ∧ m ≤ 4*(u+1) := by dsimp [u]; omega
      have rect := length_rectangle (u:=u) (by omega) len (fun d dk => by
        have rank := rank_proved m (by omega) k A hn fac d dk
        change min (min (d+1) (k-d+1)) (1+(s-2*binomialLoss k)) ≤ _ at rank
        omega)
      have long : 4*(m+2) ≤ 3*(k+1-u) := by omega
      have prod := Nat.mul_le_mul (rle.trans quarter.2) long
      have cap := Nat.mul_le_mul_left r (Nat.sub_le (m+2) r)
      nlinarith
    · have product := Nat.mul_le_mul (by omega : r ≤ m) (by omega : m+2-r ≤ m+1)
      rw [pow_two] at middle
      nlinarith

#print axioms sharp_proved
end
end XrayMath.GhostGeneral
