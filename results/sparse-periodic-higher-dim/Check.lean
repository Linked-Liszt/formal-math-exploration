import Mathlib

namespace KleinTriangle
abbrev G := Fin 2 × Fin 2
abbrev W := ℤ × ℤ

-- Gaussian integers in real and imaginary coordinates.
def x (s : G) : W :=
  if s = (0,0) then (1,0) else if s = (0,1) then (0,2)
  else if s = (1,0) then (3,4) else (0,0)
def y (s : G) : W :=
  if s = (0,0) then (3,0) else if s = (0,1) then (0,2)
  else if s = (1,0) then (1,4) else (0,0)

def corr (f : G → W) (d : G) : W :=
  (∑ i, ((f i).1 * (f (i+d)).1 + (f i).2 * (f (i+d)).2),
   ∑ i, ((f i).2 * (f (i+d)).1 - (f i).1 * (f (i+d)).2))
def power (w : W) := w.1^2 + w.2^2

theorem equal_data : ∀ d, corr x d = corr y d := by decide
theorem different_magnitude : ∀ j, power (x j) ≠ power (y (0,0)) := by decide
#print axioms equal_data
#print axioms different_magnitude
end KleinTriangle

namespace FiveSites
abbrev G := Fin 2 × Fin 4

def x (j : G) : ℤ :=
  if j.1 = 0 then ![7,7,3,5] j.2 else ![10,0,0,0] j.2
def y (j : G) : ℤ :=
  if j.1 = 0 then ![10,7,0,5] j.2 else ![7,0,3,0] j.2
def pat (f : G → ℤ) (h : G) : ℤ := ∑ j, f j * f (j+h)

theorem equal_data : ∀ h, pat x h = pat y h := by decide
theorem inequivalent_sites : ∀ a : G,
    (∃ j, ¬ (x (a+j) = 0 ↔ y j = 0)) ∧
    (∃ j, ¬ (x (a-j) = 0 ↔ y j = 0)) := by decide
#print axioms equal_data
#print axioms inequivalent_sites
end FiveSites
