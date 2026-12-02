/-
S12 of the powder ladder (lead LAT-02; Ju, arXiv 2002.02205, Table 1.1, set S12; Oishi-Tomiyasu,
arXiv 1703.08854, Table 1, group 25).  Run of 2026-11-29 (claude-opus-5-5).

STATUS OF THIS FILE: definitions and target propositions only, no proofs.
The forms `s12a`, `s12b` and the predicates `Represents`, `SameLines` are the frozen ones of
XrayMath/Powder/Targets.lean and Targets2.lean:
  s12a = 4x² + 6y² + 7z² + 3yz + 2xz + 3xy,   s12b = 4x² + 4y² + 6z² − 3xz − 2xy.
-/
import XrayMath.Powder.Targets2

namespace XrayMath.PowderS12
open XrayMath.Powder

/-- The frozen S12 target of Targets2.lean (`s12_sameLines`), as a proposition. -/
def S12Target : Prop := SameLines s12a s12b

/-- Squarefree core: both S12 forms represent every squarefree `n ≡ 1 (mod 3)` with `n > 1`. -/
def S12SquarefreeCore : Prop :=
  ∀ n : ℕ, 1 < n → n % 3 = 1 → Squarefree n → Represents s12a (n : ℤ) ∧ Represents s12b (n : ℤ)

/-- Prime-square core: `s12b` represents `p²` for every prime `p ≡ 2 (mod 3)` with `p > 5`. -/
def S12PrimeSquareCore : Prop :=
  ∀ p : ℕ, p.Prime → p % 3 = 2 → 5 < p → Represents s12b ((p : ℤ) ^ 2)

/-- Almost universality on the unit shell: both forms represent every `n ≡ 1 (mod 3)`, `n > 1`.
(Every computation so far is consistent with this; 1 itself is represented by neither form.) -/
def S12UnitUniversality : Prop :=
  ∀ n : ℤ, 1 < n → n % 3 = 1 → Represents s12a n ∧ Represents s12b n

/-! ### Targets of this run -/

/-- Target 1 (reduction): the two cores imply almost universality on the unit shell. -/
def ReductionTarget : Prop :=
  S12SquarefreeCore → S12PrimeSquareCore → S12UnitUniversality

/-- Target 2: almost universality on the unit shell implies the frozen S12 target. -/
def UniversalityTarget : Prop := S12UnitUniversality → S12Target

/-- Target 3 (unconditional square closure): if a form represents `s ≡ 1 (mod 3)`, it represents
`s² m` for every positive `m ≡ 1 (mod 3)`. -/
def SquareClosureTarget : Prop :=
  ∀ s m : ℤ, s % 3 = 1 → 0 < m → m % 3 = 1 →
    (Represents s12a s → Represents s12a (s ^ 2 * m)) ∧
    (Represents s12b s → Represents s12b (s ^ 2 * m))

end XrayMath.PowderS12
