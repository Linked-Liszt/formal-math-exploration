import Mathlib

namespace TurnpikeMultiplicity

def distances : List Nat → List Nat
  | [] => []
  | a :: tail => tail.map (· - a) ++ distances tail

def signature (w : Nat) (s : List Nat) : List Nat :=
  (List.range (w+1)).map (fun d => (distances s).count d)

def canonical (w : Nat) (s : List Nat) : List Nat :=
  min s (s.reverse.map (w - ·))

/-- Sorted, distinct point sets with common endpoints. Their complete positive
distance counts agree at every possible lag; translation and reflection are quotiented. -/
def certificate (n w : Nat) (rows : List (List Nat)) : Prop :=
  (∀ s ∈ rows, s.length = n ∧ s.head? = some 0 ∧ s.getLast? = some w ∧
    s.Pairwise (· < ·)) ∧
  (rows.map (canonical w)).Nodup ∧ (rows.map (signature w)).Pairwise (· = ·)

instance (n w : Nat) (rows : List (List Nat)) : Decidable (certificate n w rows) := by
  unfold certificate
  infer_instance

theorem six : certificate 6 17
    [[0,1,4,10,12,17], [0,1,8,11,13,17]] := by decide +kernel

theorem seven : certificate 7 12
    [[0,1,5,7,8,10,12], [0,1,2,5,7,9,12]] := by decide +kernel

theorem eight : certificate 8 13
    [[0,1,5,6,8,9,11,13], [0,1,2,5,6,8,10,13]] := by decide +kernel

theorem nine : certificate 9 11
    [[0,1,2,3,4,6,7,8,11], [0,1,4,5,6,7,8,9,11]] := by decide +kernel

set_option maxRecDepth 10000 in
theorem thirteen : certificate 13 28
    [[0,2,3,5,7,9,10,13,16,17,18,22,28], [0,2,7,9,13,14,15,17,18,19,22,25,28],
     [0,2,6,11,12,13,15,17,18,20,21,25,28], [0,2,3,5,6,9,11,13,15,16,20,21,28]] := by
  decide +kernel

set_option maxRecDepth 16000 in
theorem fourteen : certificate 14 26
    [[0,1,3,4,5,8,10,11,13,14,15,20,22,26], [0,1,3,4,7,9,10,11,12,14,16,21,22,26],
     [0,1,5,10,11,12,13,15,17,19,20,22,23,26], [0,1,7,9,11,12,13,16,18,19,21,22,23,26]] := by
  decide +kernel

set_option maxRecDepth 16000 in
theorem fifteen : certificate 15 28
    [[0,1,4,5,8,9,10,11,12,13,19,23,25,26,28], [0,1,2,3,10,13,15,16,17,19,20,21,24,25,28],
     [0,1,2,3,4,5,6,10,13,14,18,19,21,25,28], [0,1,7,8,10,11,15,19,20,22,23,24,25,26,28]] := by
  decide +kernel

#print axioms fourteen
#print axioms fifteen
#print axioms six
#print axioms seven
#print axioms eight
#print axioms nine
#print axioms thirteen
end TurnpikeMultiplicity

namespace TurnpikeMultiplicity

def circleSignature (v : Nat) (s : List Nat) : List Nat :=
  (List.range v).map fun d => (s.flatMap fun a => s.map fun b => (v+b-a)%v).count d

def gapWord (v : Nat) (s : List Nat) : List Nat :=
  (List.zipWith (fun a b => b-a) s s.tail) ++ [v+s.headD 0-s.getLastD 0]

def orbitKey (v : Nat) (s : List Nat) : Option (List Nat) :=
  let g := gapWord v s
  ((List.range g.length).flatMap fun i => [g.rotate i, g.reverse.rotate i]).min?

def circleFive : List (List Nat) :=
  [[12,18,22,27,29,30], [13,17,19,22,29,30], [4,16,20,27,29,30],
   [13,18,20,26,29,30], [9,17,24,26,29,30]]

set_option maxRecDepth 20000 in
theorem circle_six : circleFive.length = 5 ∧
    (∀ s ∈ circleFive, s.length = 6 ∧ s.Pairwise (· < ·) ∧ ∀ i ∈ s, i < 31) ∧
    (circleFive.map (orbitKey 31)).Nodup ∧
    (circleFive.map (circleSignature 31)).Pairwise (· = ·) := by decide +kernel

set_option maxRecDepth 20000 in
theorem circle_perfect : ∀ s ∈ circleFive,
    circleSignature 31 s = 6 :: List.replicate 30 1 := by decide +kernel

#print axioms circle_perfect
#print axioms circle_six
end TurnpikeMultiplicity
