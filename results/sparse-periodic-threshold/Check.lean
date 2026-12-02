import Mathlib

namespace OddPeriodic
-- Full cosets 0 and 2 modulo five, with a singleton at 1.
def x : Fin 15 → ℤ := ![3,2,6,0,0,9,0,15,0,0,18,0,21,0,0]
def y : Fin 15 → ℤ := ![7,2,2,0,0,13,0,11,0,0,22,0,17,0,0]
def autocorrelation (v : Fin 15 → ℤ) (d : Fin 15) : ℤ :=
  ∑ j, v j * v (j+d)

theorem equal_data : ∀ d, autocorrelation x d = autocorrelation y d := by decide
theorem inequivalent : ∀ i, (x i)^2 ≠ (y 0)^2 := by decide

#print axioms equal_data
#print axioms inequivalent
end OddPeriodic

namespace DifferentSupports
def x : Fin 18 → ℤ := ![33,1,0,16,4,0,23,0,0,18,2,0,25,0,0,32,0,0]
def y : Fin 18 → ℤ := ![16,4,0,17,1,0,24,0,0,31,0,0,26,2,0,33,0,0]
def pat (v : Fin 18 → ℤ) (d : Fin 18) : ℤ := ∑ j, v j * v (j+d)
theorem cross_data : ∀ d, pat x d = pat y d := by decide
theorem cross_support : ∀ a : Fin 18,
    (∃ j, ¬ (x (a+j) = 0 ↔ y j = 0)) ∧
    (∃ j, ¬ (x (a-j) = 0 ↔ y j = 0)) := by decide
#print axioms cross_data
#print axioms cross_support
end DifferentSupports

namespace MovingVacancy
def x : Fin 18 → ℤ := ![0,14,0,3,0,0,9,5,0,3,0,0,12,2,0,3,0,0]
def y : Fin 18 → ℤ := ![14,0,0,3,0,0,5,9,0,3,0,0,2,12,0,3,0,0]
theorem equal_data : ∀ d, DifferentSupports.pat x d = DifferentSupports.pat y d := by decide
theorem different_sites : ∀ a : Fin 18,
    (∃ j, ¬ (x (a+j) = 0 ↔ y j = 0)) ∧
    (∃ j, ¬ (x (a-j) = 0 ↔ y j = 0)) := by decide
#print axioms equal_data
#print axioms different_sites
end MovingVacancy

namespace FoldedLags

-- Equality of labelled folded differences from a center.
def sameLength {G : Type*} [AddCommGroup G] (p i j : G) : Prop :=
  i - p = j - p ∨ i - p = -(j - p)

theorem bisector_sum {G : Type*} [AddCommGroup G] {p i j : G}
    (hne : i ≠ j) (h : sameLength p i j) : i + j = p + p := by
  rcases h with he | he
  · exfalso
    apply hne
    calc
      i = (i - p) + p := by abel
      _ = (j - p) + p := congrArg (fun a => a + p) he
      _ = j := by abel
  · calc
      i + j = ((i-p) + (j-p)) + (p+p) := by abel
      _ = p+p := by rw [he]; abel

theorem chord_bisectors {G : Type*} [AddCommGroup G] {p q i j : G}
    (hne : i ≠ j) (h₁ : sameLength p i j) (h₂ : sameLength q i j) :
    (p-q) + (p-q) = 0 := by
  calc
    (p-q) + (p-q) = (p+p) - (q+q) := by abel
    _ = 0 := by rw [← bisector_sum hne h₁, ← bisector_sum hne h₂, sub_self]

#print axioms bisector_sum
#print axioms chord_bisectors
end FoldedLags
