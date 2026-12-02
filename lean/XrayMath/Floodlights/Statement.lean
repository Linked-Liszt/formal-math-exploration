import Mathlib

/-!
# Five vertex floodlights of aperture π/5 on a convex pentagon: statements

Run F1 of `results/five-floodlights` (see `PROOF-f1.md` there).  This file contains definitions and
target statements only.  The targets are proved by name in `XrayMath/Floodlights/Proved.lean`.

The question (O'Rourke, Shermer, Streinu 1995, case of five lights on a pentagon): can five
floodlights of aperture `π/5`, one at each vertex of a convex pentagon, always be aimed so that
together they illuminate the pentagon?  This is `PentagonTheorem` below.

What Lean proves is the reduction `MainReduction : ComputationalLemma → PentagonTheorem`.
`ComputationalLemma` is a finite exact computation (a subdivision of a box in `ℝ⁶` with an explicit
certificate on every piece), carried out by `cert_f1.c` and re-checked by `verify_f1.py`.  It is
NOT proved in Lean.
-/

open Real Set

namespace XrayMath.Floodlights

/-! ### The problem -/

/-- `cross a b = a.1 * b.2 - a.2 * b.1`, twice the signed area of the triangle `0, a, b`. -/
def cross (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

/-- The Euclidean dot product on `ℝ × ℝ`. -/
def dot (a b : ℝ × ℝ) : ℝ := a.1 * b.1 + a.2 * b.2

/-- `V 0, …, V 4` are the vertices of a convex pentagon in counterclockwise order: whenever `j`
comes strictly after `i`, and `k` strictly after `j`, in the cyclic order starting at `i`, the
triangle `V i, V j, V k` is positively oriented. -/
def ConvexPentagon (V : Fin 5 → ℝ × ℝ) : Prop :=
  ∀ i j k : Fin 5, 0 < (j - i).val → (j - i).val < (k - i).val →
    0 < cross (V j - V i) (V k - V i)

/-- The closed floodlight with apex `A`, aimed at angle `θ`, of aperture `α`: all points
`A + r (cos φ, sin φ)` with `r ≥ 0` and `θ ≤ φ ≤ θ + α`. -/
def floodlight (A : ℝ × ℝ) (θ α : ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ r φ : ℝ, 0 ≤ r ∧ θ ≤ φ ∧ φ ≤ θ + α ∧ x = (A.1 + r * cos φ, A.2 + r * sin φ)}

/-- The pentagon with vertices `V` is illuminated by five floodlights of aperture `α`, one at each
vertex, suitably aimed. -/
def Illuminable (V : Fin 5 → ℝ × ℝ) (α : ℝ) : Prop :=
  ∃ θ : Fin 5 → ℝ, convexHull ℝ (range V) ⊆ ⋃ i, floodlight (V i) (θ i) α

/-- **The pentagon case of the floodlight question.** -/
def PentagonTheorem : Prop :=
  ∀ V : Fin 5 → ℝ × ℝ, ConvexPentagon V → Illuminable V (π / 5)

/-! ### Certificates -/

/-- The closed wedge with apex `A` between the ray towards `a` and the ray towards `b`. -/
def wedge (A a b : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ cross (a - A) (x - A) ∧ 0 ≤ cross (x - A) (b - A)}

/-- The point at parameter `s` on the directed segment from `A` to `B`. -/
def lerp (A B : ℝ × ℝ) (s : ℝ) : ℝ × ℝ := (1 - s) • A + s • B

/-- The junction with slider `σ ∈ (-2, 2)` relative to the vertex `V j`: the boundary point at
signed distance `σ` (counted in edges, counterclockwise) from `V j`. -/
noncomputable def junction (V : Fin 5 → ℝ × ℝ) (j : Fin 5) (σ : ℝ) : ℝ × ℝ :=
  if σ < -1 then lerp (V (j - 2)) (V (j - 1)) (σ + 2)
  else if σ < 0 then lerp (V (j - 1)) (V j) (σ + 1)
  else if σ < 1 then lerp (V j) (V (j + 1)) σ
  else lerp (V (j + 1)) (V (j + 2)) (σ - 1)

/-- Rule O for the "all-A" set: three of the chords `V m → p (m+2)` have directions that
positively span the plane, and some point `O` lies weakly to the left of all three. -/
def PointA (V p : Fin 5 → ℝ × ℝ) : Prop :=
  ∃ (m : Fin 3 → Fin 5) (O : ℝ × ℝ),
    ((0 < cross (p (m 1 + 2) - V (m 1)) (p (m 2 + 2) - V (m 2)) ∧
      0 < cross (p (m 2 + 2) - V (m 2)) (p (m 0 + 2) - V (m 0)) ∧
      0 < cross (p (m 0 + 2) - V (m 0)) (p (m 1 + 2) - V (m 1))) ∨
     (cross (p (m 1 + 2) - V (m 1)) (p (m 2 + 2) - V (m 2)) < 0 ∧
      cross (p (m 2 + 2) - V (m 2)) (p (m 0 + 2) - V (m 0)) < 0 ∧
      cross (p (m 0 + 2) - V (m 0)) (p (m 1 + 2) - V (m 1)) < 0)) ∧
    ∀ q : Fin 3, 0 ≤ cross (p (m q + 2) - V (m q)) (O - V (m q))

/-- Rule O for the "all-B" set: three of the chords `V m → p (m+3)` have directions that
positively span the plane, and some point `O` lies weakly to the right of all three. -/
def PointB (V p : Fin 5 → ℝ × ℝ) : Prop :=
  ∃ (m : Fin 3 → Fin 5) (O : ℝ × ℝ),
    ((0 < cross (p (m 1 + 3) - V (m 1)) (p (m 2 + 3) - V (m 2)) ∧
      0 < cross (p (m 2 + 3) - V (m 2)) (p (m 0 + 3) - V (m 0)) ∧
      0 < cross (p (m 0 + 3) - V (m 0)) (p (m 1 + 3) - V (m 1))) ∨
     (cross (p (m 1 + 3) - V (m 1)) (p (m 2 + 3) - V (m 2)) < 0 ∧
      cross (p (m 2 + 3) - V (m 2)) (p (m 0 + 3) - V (m 0)) < 0 ∧
      cross (p (m 0 + 3) - V (m 0)) (p (m 1 + 3) - V (m 1)) < 0)) ∧
    ∀ q : Fin 3, cross (p (m q + 3) - V (m q)) (O - V (m q)) ≤ 0

/-- A chain certificate with tangent bound `T`: five sliders `σ j ∈ (-2, 2)` in strict order,
whose wedges `wedge (V i) (p (i+2)) (p (i+3))`, `p j = junction V j (σ j)`, have tangent at most
`T`, and for which the "all-A" and "all-B" sets are excluded by a slider rule or by rule O.
These are exactly the conditions that `cert_f1.c` and `verify_f1.py` check on a box. -/
def SliderCertificate (V : Fin 5 → ℝ × ℝ) (T : ℝ) : Prop :=
  ∃ σ : Fin 5 → ℝ,
    (∀ j, -2 < σ j ∧ σ j < 2) ∧ (∀ j, σ j - σ (j + 1) < 1) ∧
    (∀ i, 0 < dot (junction V (i + 2) (σ (i + 2)) - V i) (junction V (i + 3) (σ (i + 3)) - V i) ∧
      cross (junction V (i + 2) (σ (i + 2)) - V i) (junction V (i + 3) (σ (i + 3)) - V i)
        ≤ T * dot (junction V (i + 2) (σ (i + 2)) - V i) (junction V (i + 3) (σ (i + 3)) - V i)) ∧
    ((∃ j, σ j ≤ 0 ∧ σ (j + 2) ≤ 1) ∨ PointA V (fun j => junction V j (σ j))) ∧
    ((∃ k, 0 ≤ σ k ∧ -1 ≤ σ (k + 3)) ∨ PointB V (fun j => junction V j (σ j)))

/-- Some interior angle has tangent at most `T` (and is acute). -/
def SmallAngleCertificate (V : Fin 5 → ℝ × ℝ) (T : ℝ) : Prop :=
  ∃ i : Fin 5, cross (V (i + 1) - V i) (V (i - 1) - V i)
    ≤ T * dot (V (i + 1) - V i) (V (i - 1) - V i)

/-- The pentagon is thin about the line through two of its vertices: every vertex is within
`H / 2` times the distance of the two vertices from that line. -/
def ThinCertificate (V : Fin 5 → ℝ × ℝ) (H : ℝ) : Prop :=
  ∃ a b : Fin 5, 0 < dot (V b - V a) (V b - V a) ∧
    ∀ m : Fin 5, |cross (V b - V a) (V m - V a)| ≤ H / 2 * dot (V b - V a) (V b - V a)

/-- One of the three certificates, with the constants used in the computation:
`7265/10000 < tan (π/5)` and `3249/10000 < tan (π/10)`. -/
def Certified (V : Fin 5 → ℝ × ℝ) : Prop :=
  SmallAngleCertificate V (7265 / 10000) ∨ ThinCertificate V (3249 / 10000) ∨
    SliderCertificate V (7265 / 10000)

/-- The normalised pentagons: `V 0 = (0,0)`, `V 1 = (1,0)`, no edge longer than `V 0 V 1`, and
`V 2` at least as high as `V 4`. -/
def Normalised (V : Fin 5 → ℝ × ℝ) : Prop :=
  ConvexPentagon V ∧ V 0 = (0, 0) ∧ V 1 = (1, 0) ∧
    (∀ m : Fin 5, dot (V (m + 1) - V m) (V (m + 1) - V m) ≤ 1) ∧ (V 4).2 ≤ (V 2).2

/-- **The computational lemma.**  Every normalised pentagon has a certificate.  This is what the
exact computation establishes; it is not proved in Lean. -/
def ComputationalLemma : Prop := ∀ V : Fin 5 → ℝ × ℝ, Normalised V → Certified V

/-! ### Targets -/

/-- Target: a certified convex pentagon is illuminable with aperture `π/5`. -/
def CertificateSound : Prop :=
  ∀ V : Fin 5 → ℝ × ℝ, ConvexPentagon V → Certified V → Illuminable V (π / 5)

/-- Target: it is enough to illuminate the normalised pentagons. -/
def NormalisationReduction : Prop :=
  (∀ V : Fin 5 → ℝ × ℝ, Normalised V → Illuminable V (π / 5)) → PentagonTheorem

/-- Target: the computational lemma implies the pentagon theorem. -/
def MainReduction : Prop := ComputationalLemma → PentagonTheorem

end XrayMath.Floodlights
