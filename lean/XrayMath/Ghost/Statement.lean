/-
A Point is a pair of integer coordinates. A Direction uses the same coordinates
for a vector. The determinant det v p labels the line through p parallel to v.
The X-ray xray counts the sites on the line with label t. SevenDirections
indexes seven vectors, and Nonparallel requires every two different indices
to have nonzero determinant (in particular every vector is nonzero).
EqualXRays asks for equal counts on every integer-labelled line in every view.
The last three definitions give the two colours and the views of the example.
-/
import Mathlib

namespace XrayMath.Ghost

abbrev Point := ℤ × ℤ
abbrev Direction := ℤ × ℤ
abbrev SevenDirections := Fin 7 → Direction

def det (v p : ℤ × ℤ) : ℤ := v.1 * p.2 - v.2 * p.1

def xray (F : Finset Point) (v : Direction) (t : ℤ) : ℕ :=
  (F.filter (fun p => det v p = t)).card

def Nonparallel (D : SevenDirections) : Prop :=
  ∀ i j, i ≠ j → det (D i) (D j) ≠ 0

def EqualXRays (D : SevenDirections) (F G : Finset Point) : Prop :=
  ∀ i t, xray F (D i) t = xray G (D i) t

def disjoint_lower_bound : Prop :=
    ∀ (D : SevenDirections) (F G : Finset Point) (_ : Nonparallel D) (_ : Disjoint F G) (_ : F.Nonempty) (_ : EqualXRays D F G),
    10 ≤ F.card

def difference_lower_bound : Prop :=
    ∀ (D : SevenDirections) (F G : Finset Point) (_ : Nonparallel D) (_ : F ≠ G) (_ : EqualXRays D F G),
    10 ≤ (F \ G).card

def exampleF : Finset Point :=
  {(0,0),(1,3),(2,0),(3,-2),(4,3),(4,5),(5,1),(6,-1),(7,4),(8,2)}

def exampleG : Finset Point :=
  {(0,1),(1,-1),(2,4),(3,2),(4,-2),(4,0),(5,5),(6,3),(7,0),(8,3)}

def exampleD : SevenDirections := ![(1,0),(0,1),(1,1),(1,-1),(2,1),(1,2),(2,-1)]

def ten_attained : Prop :=
    Disjoint exampleF exampleG ∧ exampleF.card = 10 ∧ exampleG.card = 10 ∧
    Nonparallel exampleD ∧ EqualXRays exampleD exampleF exampleG

end XrayMath.Ghost
