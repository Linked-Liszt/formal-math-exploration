/-
S12: what this run proves (claude-opus-5-5, 2026-11-29).  See results/powder-s12/README.md.

The frozen target `SameLines s12a s12b` (Targets2.lean, `s12_sameLines`) is NOT proved
unconditionally.  Proved here, all kernel-checked:
* Target 1 (`ReductionTarget`): the squarefree core and the prime-square core imply that both forms
  represent every n ≡ 1 (mod 3) with n > 1.
* Target 2 (`UniversalityTarget`): that implies the frozen S12 target.
* Hence `s12_sameLines_of_cores`: SameLines s12a s12b from the two cores, and
  `binary_agreement_of_cores`: the hypothesis isolated by the third proving run
  (`s12_sameLines_of_binary_agreement`) from the two cores.
* Target 3 (`SquareClosureTarget`), unconditional: if a row represents s ≡ 1 (mod 3) it represents
  s²m for every positive m ≡ 1 (mod 3).
* Unconditional corollaries in Shells.lean: the family a² + 3b² (3 ∤ ab) and prime-square shells.
-/
import XrayMath.PowderS12.Reduction
import XrayMath.PowderS12.Closure
import XrayMath.PowderS12.Shells

namespace XrayMath.PowderS12
open XrayMath.Powder

theorem target_reduction : ReductionTarget := reduction_proved
theorem target_universality : UniversalityTarget := universality_proved
theorem target_squareClosure : SquareClosureTarget := squareClosure_proved

/-- S12 from the two cores (definitions of Statement.lean). -/
theorem s12_target_of_cores (h1 : S12SquarefreeCore) (h2 : S12PrimeSquareCore) : S12Target :=
  universality_proved (reduction_proved h1 h2)

/-- The same statement with every definition from Statement.lean written out. -/
theorem s12_sameLines_of_cores
    (h1 : ∀ n : ℕ, 1 < n → n % 3 = 1 → Squarefree n →
      Represents s12a (n : ℤ) ∧ Represents s12b (n : ℤ))
    (h2 : ∀ p : ℕ, p.Prime → p % 3 = 2 → 5 < p → Represents s12b ((p : ℤ) ^ 2)) :
    SameLines s12a s12b :=
  s12_target_of_cores h1 h2

/-- The single hypothesis of the third run's `s12_sameLines_of_binary_agreement`, from the cores. -/
theorem binary_agreement_of_cores (h1 : S12SquarefreeCore) (h2 : S12PrimeSquareCore) :
    ∀ n : ℤ, 1 < n → n % 3 = 1 → n % 16 ≠ 0 → n % 16 ≠ 4 → ¬25 ∣ n → ¬49 ∣ n →
      (s12BinaryA n ↔ s12BinaryB n) := by
  intro n hn h3 _ _ _ _
  obtain ⟨a, b⟩ := reduction_proved h1 h2 n hn h3
  obtain ⟨ea, eb⟩ := s12_binary_units_proved n h3
  exact iff_of_true (ea.mp a) (eb.mp b)

#print axioms target_reduction
#print axioms target_universality
#print axioms target_squareClosure
#print axioms s12_target_of_cores
#print axioms s12_sameLines_of_cores
#print axioms binary_agreement_of_cores
#print axioms s12_eisenstein_family
#print axioms s12_prime_square_shells

end XrayMath.PowderS12
