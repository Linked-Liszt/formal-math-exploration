import XrayMath.Ghost.Statement

namespace XrayMath.GhostGeneral
open Ghost (Point Direction det xray)
open Polynomial
noncomputable section

/-- A pair with equal full line counts. Equal cardinalities follow by summing one view.
For m ≥ 2 the pairwise determinant condition also excludes the zero direction. -/
def GhostPair {m : ℕ} (D : Fin m → Direction) (F G : Finset Point) : Prop :=
  (∀ i j, i ≠ j → det (D i) (D j) ≠ 0) ∧ Disjoint F G ∧ F.Nonempty ∧ G.Nonempty ∧
  ∀ i t, xray F (D i) t = xray G (D i) t

/-- Natural division rounds down, so (m+2)/3 is the ceiling of m/3.
Natural subtraction takes the positive part. Nat.log 2 is the floor logarithm. -/
def allowance (m : ℕ) := (m + 2) / 3 - 2 * Nat.log 2 (m ^ 2)

def MainTarget : Prop :=
  ∀ m ≥ 2, ∀ D : Fin m → Direction, ∀ F G, GhostPair D F G →
    (allowance m + 1) * (m + 1 - allowance m) ≤ 2 * F.card

/-- h indexes divided coefficients. Only indices 0 through k are used for d ≤ k. -/
def hankel (h : ℕ → ℚ) (k d : ℕ) : Matrix (Fin (k-d+1)) (Fin (d+1)) ℚ :=
  Matrix.of fun i j => h (i.val + j.val)

def binomialLoss (k : ℕ) : ℕ :=
  (Finset.range (k+1)).sup fun i => multiplicity 2 (k.choose i)

def divided (A : ℚ[X]) (k i : ℕ) := A.coeff i / (k.choose i : ℚ)

/-- The chart V=1 represents a homogeneous degree-k form by a polynomial of
degree at most k. The quotient degree bound records factors at infinity too. -/
def HasFactors (m k : ℕ) (A : ℚ[X]) : Prop :=
  m ≤ k ∧ ∃ (v : Fin m → ℚ × ℚ) (Q : ℚ[X]), Q.natDegree ≤ k-m ∧
    (∀ i j, i ≠ j → (v i).1 * (v j).2 ≠ (v i).2 * (v j).1) ∧
    A = (∏ i, (C (v i).1 * X + C (v i).2)) * Q

def RankTarget : Prop :=
  ∀ m ≥ 2, ∀ k (A : ℚ[X]), A ≠ 0 → HasFactors m k A → ∀ d ≤ k,
    min (min (d+1) (k-d+1)) (1 + ((m+2)/3 - 2 * binomialLoss k)) ≤
      (hankel (divided A k) k d).rank

/-- N indexed rational sites with rational weights. Enumerating the support
once gives N equal to the occupied-site count. -/
def mixed {N : ℕ} (p : Fin N → ℚ × ℚ) (w : Fin N → ℚ) (i j : ℕ) : ℚ :=
  ∑ s, w s * (p s).1 ^ i * (p s).2 ^ j

def LengthTarget : Prop :=
  ∀ N k (p : Fin N → ℚ × ℚ) (w : Fin N → ℚ),
    (∀ i j, i+j < k → mixed p w i j = 0) →
    ∑ d ∈ Finset.range (k+1), (hankel (fun i => mixed p w i (k-i)) k d).rank ≤ N

def SharpTarget : Prop :=
  ∀ m ≥ 1024, ∀ D : Fin m → Direction, ∀ F G, GhostPair D F G →
    let r := (m+2)/3 - Nat.log 2 m
    r * (m+2-r) ≤ 2 * F.card

def AsymptoticTarget : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ D : Fin m → Direction,
    ∀ F G, GhostPair D F G → (1/9 - ε) * (m : ℝ)^2 ≤ F.card

end
end XrayMath.GhostGeneral
