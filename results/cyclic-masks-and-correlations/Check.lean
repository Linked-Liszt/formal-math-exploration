import Mathlib

namespace A9

def x : Fin 6 → Nat := ![4,6,5,2,0,1]
def y : Fin 6 → Nat := ![4,1,0,2,5,6]

def stat (v : Fin 6 → Nat) (lags : List (Fin 6)) : Nat :=
  (List.finRange 6).foldl (fun total t =>
    total + (lags.map (fun h => v (t+h))).prod) 0

/-- Exhaust all possible next offsets, including repeats. -/
def checks : Nat → List (Fin 6) → Bool
  | 0, l => decide (stat x l = stat y l)
  | n+1, l => decide (stat x l = stat y l) &&
      (List.finRange 6).all (fun h => checks n (h::l))

private theorem sound {n : Nat} {l : List (Fin 6)} (h : checks n l = true)
    (s : List (Fin 6)) (hs : s.length ≤ n) : stat x (s ++ l) = stat y (s ++ l) := by
  induction n generalizing s l with
  | zero =>
    have : s = [] := List.length_eq_zero_iff.mp (by omega)
    subst s
    simpa [checks] using h
  | succ n ih =>
    simp only [checks, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    cases s using List.reverseRecOn with
    | nil => simpa using h.1
    | append_singleton s a =>
      have ha := h.2 a (by simp)
      have hlen : s.length ≤ n := by simpa using hs
      simpa [List.append_assoc] using ih ha s hlen

set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem allOffsets : checks 5 [] = true := by decide +kernel

theorem matches_through_five (s : List (Fin 6)) (hs : s.length ≤ 5) :
    stat x s = stat y s := by
  simpa using sound allOffsets s hs

theorem reflection_perm : ∀ t : Fin 6, y t = x (-t) := by decide +kernel
theorem distinct_rotations : ∀ t : Fin 6, ∃ j : Fin 6, y j ≠ x (t+j) := by decide +kernel

#print axioms matches_through_five
#print axioms reflection_perm
#print axioms distinct_rotations
end A9

namespace A9.Homometry

/-- Bit j is the occupancy of residue j. -/
def motifs : List Nat :=
  [23282983,23405383,27494699,39011863,39195463,43223579,43651979,54862183,
   54923863,55972423,56959303,70592023,70653223,76909597,77337997,86196583,
   86381623,86458723,87430183,90253123,101925463,102048823,102187603,106119703]

def corr (m h : Nat) : Nat :=
  ((List.range 32).filter fun j => m.testBit j && m.testBit ((j+h)%32)).length

/-- Push the occupied residues forward by j ↦ h+j or j ↦ h−j. -/
def move (m : Nat) (h : Fin 32) (reflect : Bool) : Nat :=
  (List.range 32).foldl (fun a j =>
    if m.testBit j then
      a + 2^((h.val + (if reflect then 32-j else j)) % 32)
    else a) 0

set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem size_and_weight : motifs.length = 24 ∧ motifs.Nodup ∧
    (motifs.all fun m => decide (m < 2^32 ∧ corr m 0 = 12)) = true := by decide +kernel

theorem shared_profile : ∀ h : Fin 32,
    (motifs.all fun m => decide (corr m h = corr 23282983 h)) = true := by decide +kernel

theorem distinct_bracelets : ∀ h : Fin 32, ∀ r : Bool,
    (motifs.all fun m => decide (move m h r = m ∨ move m h r ∉ motifs)) = true := by
  decide +kernel

#print axioms size_and_weight
#print axioms shared_profile
#print axioms distinct_bracelets
end A9.Homometry
