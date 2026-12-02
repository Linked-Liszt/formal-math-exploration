/-
Reduction of the S12 unit shell to its squarefree core, by strong induction on n.
Write a non-squarefree n ≡ 1 (mod 3) as p²m with p prime (p ≠ 3).
* m > 1: scale a witness for m by p.
* m = 1, p ≡ 1 (mod 3): square a witness for p.
* m = 1, p ≡ 2 (mod 3): the first test comes from a witness for 2p (halving identity); the
  second test is the prime-square hypothesis for p > 5, and explicit for p = 2, 5.
-/
import XrayMath.PowderS12.Statement
import XrayMath.PowderS12.Identities

namespace XrayMath.PowderS12
open XrayMath.Powder

private theorem sq_mod_three {p : ℕ} (h : p % 3 = 1 ∨ p % 3 = 2) : (p * p) % 3 = 1 := by
  rcases h with h | h <;> simp [Nat.mul_mod, h]

theorem binary_core_induction
    (hsf : ∀ n : ℕ, 1 < n → n % 3 = 1 → Squarefree n →
      s12BinaryA (n : ℤ) ∧ s12BinaryB (n : ℤ))
    (hsq : ∀ p : ℕ, p.Prime → p % 3 = 2 → 5 < p → s12BinaryB ((p : ℤ) ^ 2)) :
    ∀ n : ℕ, 1 < n → n % 3 = 1 → s12BinaryA (n : ℤ) ∧ s12BinaryB (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h1 h3
  by_cases hs : Squarefree n
  · exact hsf n h1 h3 hs
  obtain ⟨p, hp, hpp⟩ : ∃ p, Nat.Prime p ∧ p * p ∣ n := by
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p, hp, h⟩ := hs
    exact ⟨p, by simpa [Nat.prime_iff] using hp, h⟩
  obtain ⟨m, rfl⟩ := hpp
  have hp2 := hp.two_le
  have hp3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have h0 : p % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ p * p * m :=
        Dvd.dvd.mul_right (Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h0) p) m
      omega
    omega
  have hk : ¬ (3:ℤ) ∣ (p : ℤ) := by
    intro hd
    have : (3:ℕ) ∣ p := by exact_mod_cast hd
    omega
  have hpp1 := sq_mod_three hp3
  have hm3 : m % 3 = 1 := by
    rw [Nat.mul_mod, hpp1] at h3
    simpa using h3
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at h1
    · exact h
  by_cases hm1 : 1 < m
  · have hlt : m < p * p * m := by
      have : 4 ≤ p * p := by nlinarith
      nlinarith
    obtain ⟨hA, hB⟩ := ih m hlt hm1 hm3
    have cast : ((p * p * m : ℕ) : ℤ) = (p : ℤ) ^ 2 * (m : ℤ) := by push_cast; ring
    rw [cast]
    exact ⟨binaryA_scale hk hA, binaryB_scale hk hB⟩
  have hm : m = 1 := by omega
  subst hm
  have cast : ((p * p * 1 : ℕ) : ℤ) = (p : ℤ) ^ 2 := by push_cast; ring
  rw [cast]
  rcases hp3 with hp1 | hp2'
  · -- p ≡ 1 (mod 3): square a witness for p
    have hlt : p < p * p * 1 := by nlinarith
    obtain ⟨hA, hB⟩ := ih p hlt (by omega) hp1
    have hpz : (p : ℤ) % 3 = 1 := by omega
    exact ⟨binaryA_sq hpz hA, binaryB_sq hpz hB⟩
  · -- p ≡ 2 (mod 3)
    by_cases hpe : p = 2
    · subst hpe; exact ⟨by simpa using binaryA_four, by simpa using binaryB_four⟩
    by_cases hp5 : p = 5
    · subst hp5; exact ⟨by simpa using binaryA_25, by simpa using binaryB_25⟩
    have hgt : 5 < p := by omega
    have hlt : 2 * p < p * p * 1 := by nlinarith
    obtain ⟨hA, -⟩ := ih (2 * p) hlt (by omega) (by omega)
    have hA' : s12BinaryA (2 * (p : ℤ)) := by simpa using hA
    exact ⟨binaryA_half_sq (by omega) hA', hsq p hp hp2' hgt⟩

/-- Target 1: the squarefree and prime-square cores give almost universality on the unit shell. -/
theorem reduction_proved : ReductionTarget := by
  intro hsf hsq n hn1 hn3
  have hsf' : ∀ n : ℕ, 1 < n → n % 3 = 1 → Squarefree n →
      s12BinaryA (n : ℤ) ∧ s12BinaryB (n : ℤ) := by
    intro n h1 h3 hs
    obtain ⟨a, b⟩ := hsf n h1 h3 hs
    obtain ⟨ea, eb⟩ := s12_binary_units_proved (n : ℤ) (by omega)
    exact ⟨ea.mp a, eb.mp b⟩
  have hsq' : ∀ p : ℕ, p.Prime → p % 3 = 2 → 5 < p → s12BinaryB ((p : ℤ) ^ 2) := by
    intro p hp h2 h5
    have hpp : (p * p) % 3 = 1 := sq_mod_three (Or.inr h2)
    have hu : ((p : ℤ) ^ 2) % 3 = 1 := by
      rw [show (p : ℤ) ^ 2 = ((p * p : ℕ) : ℤ) by push_cast; ring]
      exact_mod_cast hpp
    exact (s12_binary_units_proved _ hu).2.mp (hsq p hp h2 h5)
  lift n to ℕ using (by omega)
  have key := binary_core_induction hsf' hsq' n (by omega) (by omega)
  obtain ⟨ea, eb⟩ := s12_binary_units_proved (n : ℤ) hn3
  exact ⟨ea.mpr key.1, eb.mpr key.2⟩

/-- Target 2: almost universality on the unit shell gives the frozen S12 target. -/
theorem universality_proved : UniversalityTarget := by
  intro h
  apply s12_sameLines_of_binary_agreement
  intro n h1 h3 _ _ _ _
  obtain ⟨a, b⟩ := h n h1 h3
  obtain ⟨ea, eb⟩ := s12_binary_units_proved n h3
  exact iff_of_true (ea.mp a) (eb.mp b)

end XrayMath.PowderS12
