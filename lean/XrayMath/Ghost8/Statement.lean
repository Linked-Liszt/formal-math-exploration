import XrayMath.Ghost.Statement

namespace XrayMath.Ghost8
open Ghost (Point Direction det xray)

abbrev EightDirections := Fin 8 → Direction

def Nonparallel (D : EightDirections) : Prop :=
  ∀ i j, i ≠ j → det (D i) (D j) ≠ 0

def EqualXRays (D : EightDirections) (F G : Finset Point) : Prop :=
  ∀ i t, xray F (D i) t = xray G (D i) t

def disjoint_lower_bound : Prop :=
    ∀ (D : EightDirections) (F G : Finset Point) (_ : Nonparallel D) (_ : Disjoint F G) (_ : F.Nonempty) (_ : EqualXRays D F G),
    12 ≤ F.card

def difference_lower_bound : Prop :=
    ∀ (D : EightDirections) (F G : Finset Point) (_ : Nonparallel D) (_ : F ≠ G) (_ : EqualXRays D F G),
    12 ≤ (F \ G).card

def exampleF : Finset Point :=
  {(0,0),(1,3),(2,0),(3,-2),(4,3),(4,5),(7,-1),(7,1),(8,6),(9,4),(10,1),(11,4)}

def exampleG : Finset Point :=
  {(0,1),(1,-1),(2,4),(3,1),(4,-2),(4,4),(7,0),(7,6),(8,3),(9,0),(10,5),(11,3)}

def exampleD : EightDirections := ![(1,0),(0,1),(1,1),(1,-1),(2,1),(1,2),(2,-1),(3,1)]

def twelve_attained : Prop :=
    Disjoint exampleF exampleG ∧ exampleF.card = 12 ∧ exampleG.card = 12 ∧
    Nonparallel exampleD ∧ EqualXRays exampleD exampleF exampleG

end XrayMath.Ghost8
