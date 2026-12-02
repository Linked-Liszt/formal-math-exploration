import Mathlib

namespace SmallestCaseAudits
def x : Fin 8 → ℤ := ![12,0,-4,0,-4,0,-4,0]
def y : Fin 8 → ℤ := ![17,0,-1,0,-15,0,-1,0]
def cubic (s : Fin 8 → ℤ) (a b : Fin 8) : ℤ :=
  ∑ j : Fin 8, s j * s (j-a) * s (j+b)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem equalThird : ∀ a b, cubic x a b = cubic y a b := by decide +kernel
theorem outsideShift : ∀ k : Fin 8, x k ≠ y 0 := by decide +kernel

def scan (s w : Fin 4 → ℤ) (r h : Fin 4) : ℤ :=
  ∑ j : Fin 4, (s j * w (2*r-j)) * (s (j+h) * w (2*r-(j+h)))
theorem blindTwoFrames : ∀ r h : Fin 4,
    scan ![1,2,3,4] ![1,2,5,0] r h = scan ![3,2,1,4] ![5,2,1,0] r h := by decide +kernel
theorem blindMagnitudeRatio : (3:ℤ)^2 * 3^2 ≠ 1^2 * 1^2 := by decide
#print axioms equalThird
#print axioms outsideShift
#print axioms blindTwoFrames
#print axioms blindMagnitudeRatio
end SmallestCaseAudits
