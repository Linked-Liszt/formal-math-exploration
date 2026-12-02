import XrayMath.Powder.Targets

namespace XrayMath.Powder.Mordell

open scoped NumberTheorySymbols

theorem jacobi_period {a : ℤ} {p r : ℕ} (hp : Odd p) (hr : Odd r)
    (h : (4*(a.natAbs : ℤ)) ∣ (p:ℤ)-r) : J(a | p) = J(a | r) := by
  have he : r ≡ p [MOD 4*a.natAbs] := Nat.modEq_iff_dvd.mpr (by simpa using h)
  rw [jacobiSym.mod_right a hp, jacobiSym.mod_right a hr, he]

theorem symbol_at_minus_one (m p : ℕ) (hm : 0 < m) (hp : Odd p)
    (h : (4*(m:ℤ)) ∣ (p:ℤ)+1) : J((m:ℤ) | p)=1 := by
  let r := 4*m-1
  have hr : (r:ℤ) = 4*(m:ℤ)-1 := by dsimp [r]; omega
  have hro : Odd r := Nat.odd_iff.mpr (by omega)
  rw [jacobi_period hp hro (by
    obtain ⟨k,hk⟩ := h
    exact ⟨k-1,by simp only [Int.natAbs_natCast,hr]; linarith only [hk]⟩)]
  calc
    _ = J(4*(m:ℤ) | r) := by rw [jacobiSym.mul_left, jacobiSym.at_four hro, one_mul]
    _ = J(1 | r) := jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr ⟨-1,by linarith only [hr]⟩)
    _ = 1 := jacobiSym.one_left _

theorem root_of_symbol (m p : ℕ) (c : ℤ) (hm : 0 < m) (hp : m < p)
    (hpr : p.Prime) (h : J(-c*(m:ℤ) | p) = 1) : ∃ t : ℤ, (p:ℤ) ∣ m*t^2+c := by
  let : Fact p.Prime := ⟨hpr⟩
  obtain ⟨v,hv⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  have hm' : (m : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hm hp
  let y := v / (m : ZMod p)
  refine ⟨(y.val:ℤ), (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast at hv ⊢
  rw [ZMod.natCast_zmod_val]
  dsimp [y]
  field_simp
  linear_combination -hv

theorem ap (q n : ℕ) (r : ℤ) (hq : q ≠ 0) (hu : IsCoprime r q) :
    ∃ p > n, p.Prime ∧ ∃ k : ℤ, (p:ℤ) = r+q*k := by
  obtain ⟨p,hp,hpr,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq n hq hu
  obtain ⟨k,hk⟩ := he.symm.dvd
  exact ⟨p,hp,hpr,k,by linarith⟩

end XrayMath.Powder.Mordell
