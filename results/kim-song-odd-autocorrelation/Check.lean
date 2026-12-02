import Mathlib

def word : List Nat := [1,0,0,1,0,1,0,0,0,0]
def bit (i : Nat) : Nat := (word[i % 10]! + i / 10) % 2
def oddCorr (t : Nat) : Int :=
  ((List.range 10).map fun i => if bit i = bit (i+t) then (1:Int) else -1).sum
def support := (List.range 20).filter (fun i => bit i == 1)
def differenceCount (d : List Nat) (t : Nat) : Nat :=
  (d.filter fun x => d.contains ((x+t)%20)).length

theorem obstruction :
    ((List.range 9).map fun i => oddCorr (i+1)) = [0,2,0,-2,0,2,0,-2,0] ∧
    ∀ z : Fin 20, z.val ∈ support →
      ∃ t : Fin 20, t.val ≠ 0 ∧ t.val ≠ 10 ∧ differenceCount (support.erase z.val) t.val ≠ 4 := by
  decide +kernel

#print axioms obstruction
