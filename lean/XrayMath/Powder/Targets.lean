/-
Powder ladder: target statements (lead LAT-02 and LAT-06 in the lit store).

In a primitive reciprocal basis, the ideal powder line positions of a lattice are the positive
values of its ternary quadratic form on ℤ³. Two forms with the same value set give lattices
whose line positions coincide at every resolution.

STATUS OF THIS FILE: statements only. Every `Prop` definition below is a target, not a result.
Do not edit a statement without review; prove them in
separate files that import this one.

Coefficient convention (as in Ju, arXiv 2002.02205, Table 1.1):
  tern a b c r s t x y z = a x² + b y² + c z² + r yz + s xz + t xy.
-/
import Mathlib

namespace XrayMath.Powder

/-- The ternary form a x² + b y² + c z² + r yz + s xz + t xy. -/
def tern (a b c r s t : ℤ) (x y z : ℤ) : ℤ :=
  a*x^2 + b*y^2 + c*z^2 + r*y*z + s*x*z + t*x*y

/-- `n` is a value of the form `q` on ℤ³. -/
def Represents (q : ℤ → ℤ → ℤ → ℤ) (n : ℤ) : Prop := ∃ x y z : ℤ, q x y z = n

/-- Two forms have the same value set: identical ideal powder line positions. -/
def SameLines (p q : ℤ → ℤ → ℤ → ℤ) : Prop := ∀ n : ℤ, Represents p n ↔ Represents q n

/-! ### Rung 1: a known case (LAT-06). Cubic versus two orthorhombic lattices. -/

def lat06A := tern 3 3 3 (-2) (-2) (-2)
def lat06B := tern 3 3 8 0 0 (-2)
def lat06C := tern 3 3 19 (-2) (-2) (-2)

def lat06_AB : Prop := SameLines lat06A lat06B
def lat06_AC : Prop := SameLines lat06A lat06C

/-! ### Rung 2: Ju's set S6, proved on paper in 2020. Triclinic versus face-centred orthorhombic. -/

def s6f := tern 2 6 14 (-3) (-1) 0
def s6g := tern 2 2 14 1 2 2

def s6_sameLines : Prop := SameLines s6f s6g

/-! ### Rung 3: set S5, OPEN. One coefficient away from S6. -/

def s5f := tern 2 6 41 (-3) (-1) 0
def s5g := tern 2 2 41 1 2 2

def s5_sameLines : Prop := SameLines s5f s5g

/-! ### Rung 4: set S9, OPEN. Two triclinic lattices with equal determinant. -/

def s9f := tern 3 3 7 1 2 1
def s9g := tern 3 5 5 3 1 3

def s9_sameLines : Prop := SameLines s9f s9g

end XrayMath.Powder
