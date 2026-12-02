import Mathlib

namespace XrayMath.LaueError
noncomputable section
abbrev I := Fin 3
abbrev Vec := I → ℝ
abbrev Mat := Matrix I I ℝ

def frob (X Y : Mat) : ℝ := ∑ i, ∑ j, X i j * Y i j
def sqLen (x : Vec) : ℝ := ∑ j, x j ^ 2

/-- q is any nonzero representative of the observed unsigned line. -/
structure Spots (k : ℕ) where
  h : Fin k → Vec
  q : Fin k → Vec
  w : Fin k → ℝ

def block {k} (d : Spots k) (X : Mat) (i : Fin k) (j : I) : ℝ :=
  let v := X.mulVec (d.h i)
  v j - d.q i j * (∑ l, d.q i l * v l) / sqLen (d.q i)

def gram {k} (d : Spots k) (X Y : Mat) : ℝ :=
  ∑ i, d.w i * ∑ j, block d X i j * block d Y i j

def gap {k} (d : Spots k) (B : Mat) (s : ℝ) : Prop :=
  ∀ X, frob X B = 0 → s^2 * frob X X ≤ gram d X X

/-- Squared sine bound on each measured line. A denotes the unit-Frobenius true map. -/
def Angular {k} (d : Spots k) (A : Mat) (θ : Fin k → ℝ) : Prop :=
  ∀ i, sqLen (block d A i) ≤ sqLen (A.mulVec (d.h i)) * (Real.sin (θ i))^2

def budget {k} (d : Spots k) (θ : Fin k → ℝ) : ℝ :=
  Real.sqrt (∑ i, d.w i * (sqLen (d.h i) * (Real.sin (θ i))^2))

def lineSin (A B : Mat) : ℝ := Real.sqrt (1 - (frob A B)^2)

def PerturbationTarget : Prop := ∀ {k} (d : Spots k) (A B : Mat) θ s,
  (∀ i, 0 ≤ d.w i) → frob A A = 1 → frob B B = 1 → Angular d A θ →
  0 < s → gap d B s →
  lineSin A B ≤ (budget d θ + Real.sqrt (gram d B B)) / s

def MinimumTarget : Prop := ∀ {k} (d : Spots k) (A B : Mat) θ s,
  (∀ i, 0 ≤ d.w i) → frob A A = 1 → frob B B = 1 → Angular d A θ →
  0 < s → gap d B s → (∀ X, frob X X = 1 → gram d B B ≤ gram d X X) →
  lineSin A B ≤ budget d θ / s

/-- A restricted quadratic-form identity, checked coefficientwise for rational data.
The rows of Lᵀ applied to free coordinates are the functions forms. -/
def CertificateTarget : Prop := ∀ {k m} (d : Spots k) B s (p : Fin m → ℝ)
  (forms : Fin m → Mat → ℝ), (∀ j, 0 ≤ p j) →
  (∀ X, frob X B = 0 → gram d X X - s^2 * frob X X = ∑ j, p j * (forms j X)^2) →
  gap d B s

/-- Sign-symmetric frame (±n,±n,1); weighting cancels index length. -/
def frame (n : ℝ) : Spots 4 :=
  let h : Fin 4 → Vec := ![![n,n,1], ![n,-n,1], ![-n,n,1], ![-n,-n,1]]
  ⟨h,h,fun _ => 1/(2*n^2+1)⟩

def SpreadTarget : Prop := gap (frame 1) 1 (1/2)
def NearZoneTarget : Prop := gap (frame 10) 1 (1/20)
end
end XrayMath.LaueError
