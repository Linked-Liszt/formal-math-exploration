import Mathlib

namespace ReconstructionTables

def standardize (xs : List Nat) : List Nat :=
  xs.map fun x => (xs.filter (· < x)).length

def cards (k : Nat) (xs : List Nat) : List (List Nat) :=
  (xs.sublistsLen k).map standardize

def leftPerm (n : Nat) := [1,3,0,2,6,4,7,5] ++ (List.range' 8 (n-8))
def rightPerm (n : Nat) := [2,0,3,1,5,7,4,6] ++ (List.range' 8 (n-8))

def patterns : List (List Nat) :=
  [[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],
   [1,0,2,3],[1,0,3,2],[1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0],
   [2,0,1,3],[2,0,3,1],[2,1,0,3],[2,1,3,0],[2,3,0,1],[2,3,1,0],
   [3,0,1,2],[3,0,2,1],[3,1,0,2],[3,1,2,0],[3,2,0,1],[3,2,1,0]]

private theorem of_counts {xs ys : List (List Nat)}
    (hx : xs.all (patterns.contains ·) = true)
    (hy : ys.all (patterns.contains ·) = true)
    (he : patterns.all (fun p => xs.count p == ys.count p) = true) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro p
  by_cases hp : p ∈ patterns
  · exact beq_iff_eq.mp (List.all_eq_true.mp he p hp)
  · have outside (zs : List (List Nat)) (hz : zs.all (patterns.contains ·) = true) : p ∉ zs := by
      intro hm
      exact hp (List.contains_iff_mem.mp (List.all_eq_true.mp hz p hm))
    simp [List.count_eq_zero_of_not_mem (outside xs hx), List.count_eq_zero_of_not_mem (outside ys hy)]

def FourCollision (n : Nat) : Prop :=
  (leftPerm n).insertionSort (· ≤ ·) = List.range n ∧ (rightPerm n).insertionSort (· ≤ ·) = List.range n ∧
  leftPerm n ≠ rightPerm n ∧ (cards 4 (leftPerm n)).Perm (cards 4 (rightPerm n))

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem fourCollision11 : FourCollision 11 :=
  ⟨by decide, by decide, by decide, of_counts (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem fourCollision12 : FourCollision 12 :=
  ⟨by decide, by decide, by decide, of_counts (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

def supportA : List Nat := [0,3,17,19,25,30]
def supportB : List Nat := [0,3,5,16,22,30]

def distanceCount (S : List Nat) (d : Nat) := (S.filter fun x => x+d ∈ S).length

theorem homometric30 :
    supportA ≠ supportB ∧ supportA ≠ (supportB.reverse.map (30 - ·)) ∧
    ∀ d : Fin 31, distanceCount supportA d = distanceCount supportB d := by
  decide +kernel

def ruler : List Nat := [0,1,2,3,8,12,14,18,21,26,28,31,35,39,44,47,50,54,55,56]

theorem ruler56 : ruler.length = 20 ∧ ruler.Pairwise (· < ·) ∧ ruler.head? = some 0 ∧
    ruler.getLast? = some 56 ∧ ∀ d : Fin 57, d.val > 0 → distanceCount ruler d ≤ 5 := by
  decide +kernel

#print axioms ruler56
#print axioms fourCollision11
#print axioms fourCollision12
#print axioms homometric30
end ReconstructionTables
