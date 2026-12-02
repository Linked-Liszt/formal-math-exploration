import Mathlib

/- All indices run from 0 to 99. Arrays are in increasing index order. -/
namespace GolayParity

def rowA : Array ℤ := #[
  1, 1, -1, -1, 1, 1, 1, -1, 1, -1,
  1, 1, -1, -1, 1, 1, 1, -1, 1, -1,
  -1, -1, -1, -1, -1, 1, -1, 1, 1, -1,
  -1, -1, -1, -1, -1, 1, -1, 1, 1, -1,
  1, 1, -1, -1, 1, 1, 1, -1, 1, -1,
  1, 1, 1, 1, 1, -1, 1, -1, -1, 1,
  1, 1, -1, -1, 1, 1, 1, -1, 1, -1,
  -1, -1, 1, 1, -1, -1, -1, 1, -1, 1,
  1, 1, 1, 1, 1, -1, 1, -1, -1, 1,
  -1, -1, -1, -1, -1, 1, -1, 1, 1, -1]

def rowB : Array ℤ := #[
  1, 1, -1, -1, 1, 1, 1, -1, 1, -1,
  -1, -1, 1, 1, -1, -1, -1, 1, -1, 1,
  -1, -1, -1, -1, -1, 1, -1, 1, 1, -1,
  1, 1, 1, 1, 1, -1, 1, -1, -1, 1,
  -1, -1, 1, 1, -1, -1, -1, 1, -1, 1,
  1, 1, 1, 1, 1, -1, 1, -1, -1, 1,
  1, 1, -1, -1, 1, 1, 1, -1, 1, -1,
  1, 1, -1, -1, 1, 1, 1, -1, 1, -1,
  1, 1, 1, 1, 1, -1, 1, -1, -1, 1,
  1, 1, 1, 1, 1, -1, 1, -1, -1, 1]


def paf (r : Array ℤ) (s : ℕ) : ℤ :=
  ((List.range 100).map (fun i => r[i]! * r[(i+s) % 100]!)).sum

def alternating (r : Array ℤ) : ℤ :=
  ((List.range 100).map (fun i => (-1 : ℤ)^i * r[i]!)).sum

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem binary_rows :
    rowA.size = 100 ∧ rowB.size = 100 ∧
    (∀ i : Fin 100, rowA[i.val]! = 1 ∨ rowA[i.val]! = -1) ∧
    (∀ i : Fin 100, rowB[i.val]! = 1 ∨ rowB[i.val]! = -1) := by
  decide +kernel

theorem endpoints :
    rowA.toList.sum = 2 ∧ rowB.toList.sum = 14 ∧
    alternating rowA = 10 ∧ alternating rowB = 10 := by decide +kernel

theorem complementary :
    ∀ s : Fin 100, s ≠ 0 → paf rowA s.val + paf rowB s.val = 0 := by
  intro s hs
  fin_cases s <;> first | contradiction | decide +kernel

#print axioms binary_rows
#print axioms endpoints
#print axioms complementary
end GolayParity
