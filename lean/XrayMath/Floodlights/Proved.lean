import XrayMath.Floodlights.Normalise

/-!
# Five vertex floodlights on a convex pentagon: what is proved in Lean

Each target of `Statement.lean` is proved here by name.

* `CertificateSound_proved`: a convex pentagon with a small-angle, thin or slider certificate is
  illuminated by five vertex floodlights of aperture `π/5`.
* `NormalisationReduction_proved`: it is enough to treat normalised pentagons.
* `MainReduction_proved`: `ComputationalLemma → PentagonTheorem`.

`ComputationalLemma` itself (every normalised pentagon has a certificate) is established by the
exact computation of `results/five-floodlights` (`cert_f1.c`, re-checked by `verify_f1.py`) and
is not proved in Lean.  So `PentagonTheorem` is NOT a Lean theorem; it is a Lean theorem modulo
that named hypothesis.
-/

namespace XrayMath.Floodlights

theorem CertificateSound_proved : CertificateSound := certificate_sound

theorem NormalisationReduction_proved : NormalisationReduction := normalisation_reduction

theorem MainReduction_proved : MainReduction := main_reduction

#print axioms CertificateSound_proved
#print axioms NormalisationReduction_proved
#print axioms MainReduction_proved
#print axioms chain_cover
#print axioms wedge_subset_light
#print axioms proper_wedge
#print axioms tan_pi_div_five_gt

end XrayMath.Floodlights
