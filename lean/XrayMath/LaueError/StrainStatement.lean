import XrayMath.LaueError.Statement

namespace XrayMath.LaueError
noncomputable section

/-- C = ‖B₀‖_F B₀⁻¹ includes the reciprocal scale choice. Negative symmetric
trace-free reciprocal distortion is the first-order direct strain in a reference frame. -/
def strainComponent (C X : Mat) (i j : I) : ℝ :=
  -((X*C) i j + (X*C) j i)/2 + (if i = j then (X*C).trace/3 else 0)

/-- Coefficient of the (p,q) entry of a fitted map in one reported component. -/
def sensitivity (C : Mat) (i j : I) : Mat := fun p q =>
  -((if p = i then C q j else 0) + (if p = j then C q i else 0))/2 +
    (if i = j then C q p / 3 else 0)

def ComponentTarget : Prop := ∀ (C A B : Mat) (i j : I) (δ : ℝ),
  frob A A = 1 → frob B B = 1 → 0 ≤ frob A B → lineSin A B ≤ δ →
  |strainComponent C A i j - strainComponent C B i j| ≤
    Real.sqrt (frob (sensitivity C i j) (sensitivity C i j)) * (δ + δ^2)

end
end XrayMath.LaueError
