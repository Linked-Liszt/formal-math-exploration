import Mathlib

namespace FugledeD7

/-- The three directions of the normalized triangle (0,0),(1,0),(0,1)
are vertical, horizontal, and of slope -1. -/
def triDir (x y : ZMod 5) : Prop := x = 0 ∨ y = 0 ∨ x + y = 0

instance (x y : ZMod 5) : Decidable (triDir x y) := by
  unfold triDir
  infer_instance

/-- A cap point outside the three sides cannot extend the triangle using
only those three directions. This is the finite lemma in the p=5 control. -/
theorem noFourthPoint :
    ∀ x y : ZMod 5, x ≠ 0 → y ≠ 0 → x+y ≠ 1 →
    ¬ (triDir x y ∧ triDir (x-1) y ∧ triDir x (y-1)) := by
  decide +kernel

/-- Abstract pair-count obstruction after the geometric reductions. -/
theorem countObstruction {α : Type*} (D : Finset α) (r : α → ℕ)
    (p c : ℕ) (hD : D.card ≤ 1 + 3*(p+1))
    (hr : ∀ d ∈ D, r d ≤ c) (cover : ∑ d ∈ D, r d = p*(2*p-1))
    (gap : c*(1+3*(p+1)) < p*(2*p-1)) : False := by
  have h : ∑ d ∈ D, r d ≤ ∑ _d ∈ D, c := Finset.sum_le_sum hr
  simp only [Finset.sum_const, smul_eq_mul] at h
  rw [cover] at h
  have := Nat.mul_le_mul_right c hD
  rw [Nat.mul_comm c] at gap
  omega

theorem thirteenGap : 7*(1+3*(13+1)) < 13*(2*13-1) := by decide

/-- Coordinates of F₂² are the low two bits of a member of Fin 4.
A Fin 16 bit mask encodes a subset of the four grid sites. -/
def sites (s : Fin 16) : List (Fin 4) :=
  (List.finRange 4).filter fun i => s.val.testBit i.val

def phase (x y : Fin 4) : Bool :=
  (x.val.testBit 0 && y.val.testBit 0) ^^ (x.val.testBit 1 && y.val.testBit 1)

/-- Two binary character columns are orthogonal iff they agree and
disagree equally often on the support. -/
def basisTest (s b : Fin 16) : Bool :=
  (sites s).length == (sites b).length &&
  (sites b).all fun u => (sites b).all fun v =>
    u == v || 2 * ((sites s).countP fun x => phase x u != phase x v) == (sites s).length

def tilingTest (s t : Fin 16) : Bool :=
  let sums := (sites s).flatMap fun x => (sites t).map fun y => x.val ^^^ y.val
  (List.range 4).all fun z => sums.count z == 1

theorem fugledeBinaryPlane : ∀ s : Fin 16, s ≠ 0 →
    ((∃ b : Fin 16, basisTest s b = true) ↔
      (∃ t : Fin 16, tilingTest s t = true)) := by
  decide +kernel

#print axioms fugledeBinaryPlane
#print axioms noFourthPoint
#print axioms countObstruction
#print axioms thirteenGap
end FugledeD7
