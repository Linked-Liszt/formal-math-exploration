/-
results/five-floodlights/Check-f1.lean  (run F1; check from lean/ with
  ./capped.sh -m 8G lake env lean ../results/five-floodlights/Check-f1.lean
after `./capped.sh -m 16G lake build XrayMath.Floodlights.Proved`)

This file proves nothing new.  It restates, from the library `lean/XrayMath/Floodlights/`, what Lean
establishes for the pentagon case of the vertex-floodlight question, so that a reader can see the
statements and the axioms in one place.

Formal (no sorry, no native_decide, standard axioms):
* `MainReduction_proved : ComputationalLemma → PentagonTheorem`.
* `CertificateSound_proved`: each of the three certificates gives five floodlights of aperture π/5.
* `NormalisationReduction_proved`: it is enough to treat normalised pentagons.

NOT formal: `ComputationalLemma` (every normalised pentagon has a certificate).  It is established by
the exact computation `cert_f1.c`, re-checked by `verify_f1.py`.  So `PentagonTheorem` is a Lean
theorem only modulo that named hypothesis.
-/
import XrayMath.Floodlights.Proved

open XrayMath.Floodlights Real Set

/-- The problem: every convex pentagon is illuminated by five floodlights of aperture `π/5`, one at
each vertex. -/
example : PentagonTheorem ↔
    ∀ V : Fin 5 → ℝ × ℝ, ConvexPentagon V →
      ∃ θ : Fin 5 → ℝ, convexHull ℝ (range V) ⊆ ⋃ i, floodlight (V i) (θ i) (π / 5) :=
  Iff.rfl

/-- What Lean proves. -/
example : ComputationalLemma → PentagonTheorem := MainReduction_proved

/-- The named hypothesis, unfolded one step. -/
example : ComputationalLemma ↔
    ∀ V : Fin 5 → ℝ × ℝ, Normalised V →
      SmallAngleCertificate V (7265 / 10000) ∨ ThinCertificate V (3249 / 10000) ∨
        SliderCertificate V (7265 / 10000) :=
  Iff.rfl

#print axioms MainReduction_proved
#print axioms CertificateSound_proved
#print axioms NormalisationReduction_proved
