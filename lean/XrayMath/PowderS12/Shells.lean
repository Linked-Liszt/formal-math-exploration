/-
Unconditional corollaries.
* An explicit infinite family: n = a² + 3b² with 3 ∤ a, 3 ∤ b is represented by both rows.
* Prime-square shells from the square closure: both rows represent every positive n ≡ 1 (mod 3)
  divisible by p² for each listed prime p ≡ 1 (mod 3), p < 100 (one witness per row and prime).
-/
import XrayMath.PowderS12.Closure

namespace XrayMath.PowderS12
open XrayMath.Powder

theorem s12_eisenstein_family (a b : ℤ) (ha : ¬ (3:ℤ) ∣ a) (hb : ¬ (3:ℤ) ∣ b) :
    Represents s12a (a ^ 2 + 3 * b ^ 2) ∧ Represents s12b (a ^ 2 + 3 * b ^ 2) := by
  have ha2 : a ^ 2 % 3 = 1 := by
    have h1 : a % 3 = 1 ∨ a % 3 = 2 := by omega
    rw [pow_two, Int.mul_emod]
    rcases h1 with h1 | h1 <;> rw [h1] <;> norm_num
  have hn : (a ^ 2 + 3 * b ^ 2) % 3 = 1 := by omega
  obtain ⟨ea, eb⟩ := s12_binary_units_proved _ hn
  refine ⟨ea.mpr ⟨a, b, 0, by unfold normSeven; ring, ?_⟩,
    eb.mpr ⟨2*a, 2*b, 0, by unfold normFour; ring, ⟨a, by ring⟩, ⟨b, by ring⟩, ?_⟩⟩
  · have e : normSeven b 0 = b * b := by unfold normSeven; ring
    rw [e]; exact not_three_dvd_mul hb hb
  · have e : normFour (2*b) 0 = 4 * (b * b) := by unfold normFour; ring
    rw [e]; exact not_three_dvd_mul (by norm_num) (not_three_dvd_mul hb hb)

private theorem shell_of_witness (p : ℤ) (hp : p % 3 = 1) (hA : Represents s12a p)
    (hB : Represents s12b p) (n : ℤ) (hn : 0 < n) (h3 : n % 3 = 1) (hd : p ^ 2 ∣ n) :
    Represents s12a n ∧ Represents s12b n := by
  obtain ⟨m, rfl⟩ := hd
  have hp0 : p ≠ 0 := by rintro rfl; norm_num at hp
  have hp2 : 0 < p ^ 2 := by positivity
  have hm : 0 < m := by
    by_contra hm
    push Not at hm
    nlinarith
  have hpp : p ^ 2 % 3 = 1 := by
    rw [pow_two, Int.mul_emod, hp]; norm_num
  have hm3 : m % 3 = 1 := by
    rw [Int.mul_emod, hpp] at h3
    omega
  obtain ⟨cA, cB⟩ := squareClosure_proved p m hp hm hm3
  exact ⟨cA hA, cB hB⟩

/-- Both rows represent every positive `n ≡ 1 (mod 3)` divisible by `p²`, for each listed prime. -/
theorem s12_prime_square_shells (n : ℤ) (hn : 0 < n) (h3 : n % 3 = 1)
    (hd : ∃ p ∈ ([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97] : List ℤ), p ^ 2 ∣ n) :
    Represents s12a n ∧ Represents s12b n := by
  obtain ⟨p, hp, hpd⟩ := hd
  have w (x y z x' y' z' : ℤ) (q : ℤ) (hq : q % 3 = 1) (h1 : s12a x y z = q)
      (h2 : s12b x' y' z' = q) (hq2 : q ^ 2 ∣ n) : Represents s12a n ∧ Represents s12b n :=
    shell_of_witness q hq ⟨x, y, z, h1⟩ ⟨x', y', z', h2⟩ n hn h3 hq2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact w 0 0 (-1) (-1) 0 (-1) 7 (by norm_num) (by unfold s12a tern; norm_num)
      (by unfold s12b tern; norm_num) hpd
  · exact w (-1) (-1) 0 (-1) 0 1 13 (by norm_num) (by unfold s12a tern; norm_num)
      (by unfold s12b tern; norm_num) hpd
  · exact w (-2) 0 1 (-1) 1 1 19 (by norm_num) (by unfold s12a tern; norm_num)
      (by unfold s12b tern; norm_num) hpd
  · exact w (-1) (-1) 2 (-3) (-1) (-1) 31 (by norm_num) (by unfold s12a tern; norm_num)
      (by unfold s12b tern; norm_num) hpd
  · exact w 0 (-2) (-1) (-1) (-3) (-1) 37 (by norm_num) (by unfold s12a tern; norm_num)
      (by unfold s12b tern; norm_num) hpd
  · exact w (-3) 1 (-1) (-3) 1 (-1) 43 (by norm_num) (by unfold s12a tern; norm_num)
      (by unfold s12b tern; norm_num) hpd
  · exact w (-1) 0 3 (-3) 1 1 61 (by norm_num) (by unfold s12a tern; norm_num)
      (by unfold s12b tern; norm_num) hpd
  · exact w (-1) (-3) 0 (-1) 0 3 67 (by norm_num) (by unfold s12a tern; norm_num)
      (by unfold s12b tern; norm_num) hpd
  · exact w (-1) 0 (-3) (-1) 1 3 73 (by norm_num) (by unfold s12a tern; norm_num)
      (by unfold s12b tern; norm_num) hpd
  · exact w (-4) 0 (-1) (-3) 2 1 79 (by norm_num) (by unfold s12a tern; norm_num)
      (by unfold s12b tern; norm_num) hpd
  · exact w (-5) 0 1 (-1) (-5) (-1) 97 (by norm_num) (by unfold s12a tern; norm_num)
      (by unfold s12b tern; norm_num) hpd

end XrayMath.PowderS12
