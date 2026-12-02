import Mathlib

/-! Coordinate certificate over ℤ[√5]. The integral tensors below are ten times the
Haar averages. Their images divided by ten in ℚ(√5) give the normalized tensors. -/
namespace DihedralFive

abbrev Signal := Fin 5 → Zsqrtd 5

def x : Signal := ![⟨8, 3⟩, ⟨-2, 5⟩, ⟨3, -5⟩, ⟨-2, -7⟩, ⟨18, 4⟩]
def y : Signal := ![⟨13, -2⟩, ⟨-7, -6⟩, ⟨-7, 3⟩, ⟨18, 5⟩, ⟨8, 0⟩]

def image (v : Signal) (a : Fin 5) (flip : Bool) : Signal :=
  fun i => v (if flip then a - i else a + i)

/-- Sum of a tensor coordinate over both orientations and all five origins. -/
def momentSum (v : Signal) (indices : List (Fin 5)) : Zsqrtd 5 :=
  let entry (a : Fin 5) (flip : Bool) := (indices.map (image v a flip)).prod
  ((List.finRange 5).map fun a => entry a false + entry a true).sum

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem equal_moments :
    (∀ i, momentSum x [i] = momentSum y [i]) ∧
    (∀ i j, momentSum x [i,j] = momentSum y [i,j]) ∧
    (∀ i j k, momentSum x [i,j,k] = momentSum y [i,j,k]) := by
  decide +kernel

theorem outside_orbit : ∀ a flip, y ≠ image x a flip := by
  have h : ∀ a flip, y 0 ≠ image x a flip 0 := by decide +kernel
  exact fun a flip e => h a flip (congrFun e 0)

#print axioms equal_moments
#print axioms outside_orbit
end DihedralFive
