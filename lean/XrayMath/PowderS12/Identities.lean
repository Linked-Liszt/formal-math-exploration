/-
Polynomial identities for the two binary tests of XrayMath/Powder/S12Binary.lean:
  s12BinaryA n : n = u² + 3 N(v,w),  N(v,w) = v² − v w + 2 w²,  3 ∤ N(v,w);
  s12BinaryB n : 4n = U² + 3 G(V,w), G(V,w) = V² + 4 w²,  U ≡ V ≡ w (mod 2), 3 ∤ G(V,w).
Scaling:  A(n) → A(k² n), B(n) → B(k² n) for 3 ∤ k.
Squaring: A(s) → A(s²), B(s) → B(s²) for s ≡ 1 (mod 3).
Halving:  A(2s) → A(s²) for 2s ≡ 1 (mod 3).
-/
import XrayMath.Powder.S12Binary

namespace XrayMath.PowderS12
open XrayMath.Powder

theorem not_three_dvd_mul {a b : ℤ} (ha : ¬ (3:ℤ) ∣ a) (hb : ¬ (3:ℤ) ∣ b) :
    ¬ (3:ℤ) ∣ a * b := by
  intro h
  have h1 : a % 3 = 1 ∨ a % 3 = 2 := by omega
  have h2 : b % 3 = 1 ∨ b % 3 = 2 := by omega
  have h3 : (a * b) % 3 = 0 := by omega
  rw [Int.mul_emod] at h3
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at h3 <;> norm_num at h3

/-- If `s = a² + 3t` and `s ≡ c (mod 3)` with `c` not divisible by 3, then `3 ∤ a`. -/
theorem not_three_dvd_of_eq {s a t : ℤ} (h : s = a ^ 2 + 3 * t) (hs : ¬ (3:ℤ) ∣ s) :
    ¬ (3:ℤ) ∣ a := by
  intro ha
  apply hs
  rw [h]
  exact dvd_add (dvd_pow ha (by norm_num)) (dvd_mul_right 3 _)

theorem binaryA_scale {n k : ℤ} (hk : ¬ (3:ℤ) ∣ k) (h : s12BinaryA n) :
    s12BinaryA (k ^ 2 * n) := by
  obtain ⟨u, v, w, rfl, hd⟩ := h
  refine ⟨k*u, k*v, k*w, by unfold normSeven; ring, ?_⟩
  have e : normSeven (k*v) (k*w) = (k*k) * normSeven v w := by unfold normSeven; ring
  rw [e]
  exact not_three_dvd_mul (not_three_dvd_mul hk hk) hd

theorem binaryB_scale {n k : ℤ} (hk : ¬ (3:ℤ) ∣ k) (h : s12BinaryB n) :
    s12BinaryB (k ^ 2 * n) := by
  obtain ⟨u, v, w, h4, ⟨a, ha⟩, ⟨b, hb⟩, hd⟩ := h
  refine ⟨k*u, k*v, k*w, ?_, ⟨k*a, ?_⟩, ⟨k*b, ?_⟩, ?_⟩
  · have e : 4 * (k ^ 2 * n) = k ^ 2 * (4 * n) := by ring
    rw [e, h4]; unfold normFour; ring
  · rw [← mul_add, ha]; ring
  · rw [← mul_add, hb]; ring
  · have e : normFour (k*v) (k*w) = (k*k) * normFour v w := by unfold normFour; ring
    rw [e]
    exact not_three_dvd_mul (not_three_dvd_mul hk hk) hd

/-- Squaring for the first test: `s = a² + 3N(b,c)` gives `s² = (a² − 3N(b,c))² + 3N(2ab, 2ac)`. -/
theorem binaryA_sq {s : ℤ} (hs : s % 3 = 1) (h : s12BinaryA s) : s12BinaryA (s ^ 2) := by
  obtain ⟨a, b, c, hsd, hd⟩ := h
  have ha : ¬ (3:ℤ) ∣ a := not_three_dvd_of_eq hsd (by omega)
  refine ⟨a ^ 2 - 3 * normSeven b c, 2*a*b, 2*a*c, ?_, ?_⟩
  · rw [hsd]; unfold normSeven; ring
  · have e : normSeven (2*a*b) (2*a*c) = 4 * ((a*a) * normSeven b c) := by
      unfold normSeven; ring
    rw [e]
    exact not_three_dvd_mul (by norm_num) (not_three_dvd_mul (not_three_dvd_mul ha ha) hd)

/-- Squaring for the second test: `4s = U² + 3G` gives `4s² = (2s − 3G)² + 3·U²G`. -/
theorem binaryB_sq {s : ℤ} (hs : s % 3 = 1) (h : s12BinaryB s) : s12BinaryB (s ^ 2) := by
  obtain ⟨U, V, w, h4, ⟨a, ha⟩, ⟨b, hb⟩, hd⟩ := h
  have hU : ¬ (3:ℤ) ∣ U := by
    intro hdiv
    have h3 : (3:ℤ) ∣ 4 * s := by
      rw [h4]; exact dvd_add (dvd_pow hdiv (by norm_num)) (dvd_mul_right 3 _)
    omega
  refine ⟨2 * s - 3 * normFour V w, U*V, U*w, ?_,
    ⟨s - 6*b^2 + 6*b*w - 8*w^2 + a*w, ?_⟩, ⟨U*b, ?_⟩, ?_⟩
  · have e : normFour (U*V) (U*w) = U ^ 2 * normFour V w := by unfold normFour; ring
    have hU2 : U ^ 2 = 4 * s - 3 * normFour V w := by linarith
    rw [e, hU2]; ring
  · have hU' : U = 2*a - w := by linarith
    have hV' : V = 2*b - w := by linarith
    subst hU' hV'
    unfold normFour; ring
  · rw [← mul_add, hb]; ring
  · have e : normFour (U*V) (U*w) = (U*U) * normFour V w := by unfold normFour; ring
    rw [e]
    exact not_three_dvd_mul (not_three_dvd_mul hU hU) hd

/-- Halving for the first test: `2s = a² + 3N(b,c)` gives `s² = (s − 3N(b,c))² + 3N(ab, ac)`. -/
theorem binaryA_half_sq {s : ℤ} (hs : (2 * s) % 3 = 1) (h : s12BinaryA (2 * s)) :
    s12BinaryA (s ^ 2) := by
  obtain ⟨a, b, c, h2, hd⟩ := h
  have ha : ¬ (3:ℤ) ∣ a := not_three_dvd_of_eq h2 (by omega)
  refine ⟨s - 3 * normSeven b c, a*b, a*c, ?_, ?_⟩
  · have e : normSeven (a*b) (a*c) = a ^ 2 * normSeven b c := by unfold normSeven; ring
    have ha2 : a ^ 2 = 2 * s - 3 * normSeven b c := by linarith
    rw [e, ha2]; ring
  · have e : normSeven (a*b) (a*c) = (a*a) * normSeven b c := by unfold normSeven; ring
    rw [e]
    exact not_three_dvd_mul (not_three_dvd_mul ha ha) hd

theorem binaryA_four : s12BinaryA 4 := ⟨1, 1, 0, by norm_num [normSeven], by norm_num [normSeven]⟩
theorem binaryB_four : s12BinaryB 4 :=
  ⟨2, 2, 0, by norm_num [normFour], ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num [normFour]⟩
theorem binaryA_25 : s12BinaryA 25 := ⟨1, 0, 2, by norm_num [normSeven], by norm_num [normSeven]⟩
theorem binaryB_25 : s12BinaryB 25 :=
  ⟨2, 4, 2, by norm_num [normFour], ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num [normFour]⟩

end XrayMath.PowderS12
