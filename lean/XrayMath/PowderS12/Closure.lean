/-
Unconditional square closure (Target 3).  Work in the index-three superlattices SuperA, SuperB of
XrayMath/Powder/Shells12.lean, where on the shell n ≡ 1 (mod 3) each S12 row is equivalent to an
"off-line" superlattice witness (`s12_unit_planes_proved`).

Given an off-line witness x of norm s and any superlattice witness y of norm m (these exist for every
positive m ≡ 1 mod 3, `s12_super_units_proved`):
* if y is off-line, s·y is an off-line witness of s²m;
* otherwise z = B(x,y)·x − s·y has norm s²m (B the polar form) and is off-line, by a residue check
  modulo 3.
-/
import XrayMath.PowderS12.Statement
import XrayMath.PowderS12.Identities

namespace XrayMath.PowderS12
open XrayMath.Powder ShellCertificate Shells12

/-- The polar form B(x,y) = q(x+y) − q(x) − q(y). -/
def polar {R : Type*} [CommRing R] (f : Form) (x₁ y₁ z₁ x₂ y₂ z₂ : R) : R :=
  2*f.a*x₁*x₂ + 2*f.b*y₁*y₂ + 2*f.c*z₁*z₂ + f.r*(y₁*z₂ + z₁*y₂) + f.s*(x₁*z₂ + z₁*x₂) +
    f.t*(x₁*y₂ + y₁*x₂)

theorem reflect_eval (f : Form) (x₁ y₁ z₁ x₂ y₂ z₂ : ℤ) :
    let s := f.eval x₁ y₁ z₁
    let B := polar f x₁ y₁ z₁ x₂ y₂ z₂
    f.eval (B*x₁ - s*x₂) (B*y₁ - s*y₂) (B*z₁ - s*z₂) = s ^ 2 * f.eval x₂ y₂ z₂ := by
  simp only [Form.eval, polar]
  ring

private theorem cast_polar (f : Form) (x₁ y₁ z₁ x₂ y₂ z₂ : ℤ) :
    ((polar f x₁ y₁ z₁ x₂ y₂ z₂ : ℤ) : ZMod 3) =
      polar f (x₁ : ZMod 3) y₁ z₁ x₂ y₂ z₂ := by
  simp [polar]

private theorem mod3_mul {a b : ℤ} (ha : a % 3 = 1) (hb : b % 3 = 1) : (a * b) % 3 = 1 := by
  rw [Int.mul_emod, ha, hb]; norm_num

private theorem dvd_of_mul {s v : ℤ} (hs : ¬ (3:ℤ) ∣ s) (h : (3:ℤ) ∣ s * v) : (3:ℤ) ∣ v := by
  by_contra hv; exact not_three_dvd_mul hs hv h

private theorem cv (t : ℤ) : (3 ∣ t) ↔ (t : ZMod 3) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd t 3).symm

/-- The generic closure step for a superlattice form `f`, given the residue check `ht`. -/
private theorem closure_step (f : Form)
    (ht : ∀ a b c d : ZMod 3, f.eval a b c = 1 → f.eval d 0 0 = 1 → ¬(b = 0 ∧ c = 0) →
      ¬(polar f a b c d 0 0 * b = 0 ∧ polar f a b c d 0 0 * c = 0))
    (s m : ℤ) (hs : s % 3 = 1) (hm3 : m % 3 = 1)
    (hx : s12OffLine f s) (hy : Represents f.eval m) : s12OffLine f (s ^ 2 * m) := by
  obtain ⟨x₁, y₁, z₁, ex, offx⟩ := hx
  obtain ⟨x₂, y₂, z₂, ey⟩ := hy
  have hs3 : ¬ (3:ℤ) ∣ s := by omega
  by_cases offy : ¬(3 ∣ y₂ ∧ 3 ∣ z₂)
  · refine ⟨s*x₂, s*y₂, s*z₂, by rw [form_smul, ey], ?_⟩
    rintro ⟨h1, h2⟩
    exact offy ⟨dvd_of_mul hs3 h1, dvd_of_mul hs3 h2⟩
  push Not at offy
  obtain ⟨hy₂, hz₂⟩ := offy
  have key := reflect_eval f x₁ y₁ z₁ x₂ y₂ z₂
  simp only [ex, ey] at key
  refine ⟨_, _, _, key, ?_⟩
  rw [cv, cv]
  have castS : (s : ZMod 3) = 1 := (ZMod.intCast_eq_intCast_iff _ 1 3).mpr hs
  have castM : (m : ZMod 3) = 1 := (ZMod.intCast_eq_intCast_iff _ 1 3).mpr hm3
  have ex' : f.eval (x₁ : ZMod 3) y₁ z₁ = 1 := by rw [← cast_eval, ex, castS]
  have ey0 : (y₂ : ZMod 3) = 0 := (cv _).mp hy₂
  have ez0 : (z₂ : ZMod 3) = 0 := (cv _).mp hz₂
  have ey' : f.eval (x₂ : ZMod 3) 0 0 = 1 := by
    have e1 : f.eval (x₂ : ZMod 3) y₂ z₂ = 1 := by rw [← cast_eval, ey, castM]
    rwa [ey0, ez0] at e1
  have offx' : ¬((y₁ : ZMod 3) = 0 ∧ (z₁ : ZMod 3) = 0) := by
    rw [← cv, ← cv]; exact offx
  have h := ht _ _ _ _ ex' ey' offx'
  push_cast
  rw [castS, ey0, ez0, cast_polar, ey0, ez0]
  simpa using h

/-- Target 3: square closure for both rows, unconditionally. -/
theorem squareClosure_proved : SquareClosureTarget := by
  intro s m hs hm hm3
  have hsm : (s ^ 2 * m) % 3 = 1 := by rw [pow_two]; exact mod3_mul (mod3_mul hs hs) hm3
  obtain ⟨hsA, hsB⟩ := s12_unit_planes_proved s hs
  obtain ⟨hnA, hnB⟩ := s12_unit_planes_proved (s ^ 2 * m) hsm
  obtain ⟨supA, supB⟩ := s12_super_units_proved m hm hm3
  constructor
  · intro h
    exact hnA.mpr (closure_step SuperA (by decide) s m hs hm3 (hsA.mp h) supA)
  · intro h
    exact hnB.mpr (closure_step SuperB (by decide) s m hs hm3 (hsB.mp h) supB)

end XrayMath.PowderS12
