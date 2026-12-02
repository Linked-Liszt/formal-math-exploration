import XrayMath.Rounding.Statement

/-!
# Further targets (added after `Statement.lean` was frozen; nothing there is changed)

1. Noise on the grids: a data vector within `ε < 1/6` of ANY real solution still decodes to the image. On the
   5 × 5 and 7 × 9 grids unconditionally; on Example 12 conditional on the kernel statement. `1/6` is the best
   possible constant for any decoder (`SharpTarget`).
2. A counterexample to the "only if" half of Theorem 2 of Ascolese–Dulio–Pagani (DAM 356 (2024) 293–306). That
   theorem says: for an even simple cycle `S` valid for the `M × N` grid, `S` is a set of uniqueness iff every
   `w = ±(u(I') - u(J'))` (`I' ⊆ I`, `J' ⊆ J`) has `|w₁| ≥ M - h` or `|w₂| ≥ N - k`. Here `S` is the six directions
   (0,1), (2,1), (1,3), (1,0), (3,-1), (1,-6), with `I = {(1,0), (3,-1)}`, `J` the other four, `u(I) = u(J) = (4,-1)`;
   the grid is 9 × 14 (`h = 8`, `k = 12`, `M - h = 1`, `N - k = 2`). The vector `w = (0,1) = u({(0,1)}) - u(∅)` violates
   the condition, but every binary image on the grid is determined by its line sums.
-/

namespace XrayMath.Rounding

/-- Any data vector within `ε < ε₀` (entrywise) of a real solution decodes to the image. -/
def GridNoiseTarget (S : List (ℕ × ℤ)) (M N w n : ℕ) (lam δ : ℕ × ℕ) (ε₀ : ℝ) : Prop :=
  ∀ x : ℕ × ℕ → ℤ, IsBinary x → OnGrid M N x → ∀ y₀ : ℕ × ℕ → ℝ, OnGrid M N y₀ →
    (∀ v ∈ S, ∀ t, lineSum M N v t y₀ = lineSum M N v t (fun z => (x z : ℝ))) →
    ∀ (y : ℕ × ℕ → ℝ) (ε : ℝ), (∀ z, |y z - y₀ z| ≤ ε) → ε < ε₀ →
      decodeImage (translate (n := n) S w) (shifted lam w) (shifted δ w) y = x

def Grid55NoiseTarget : Prop := GridNoiseTarget [(1, 0), (1, 2), (0, 1), (2, 1)] 5 5 1 1 (0, 0) (2, 2) (1 / 6)

def Grid79NoiseTarget : Prop := GridNoiseTarget [(1, 0), (0, 1), (2, 3), (3, 4)] 7 9 1 1 (0, 0) (3, 4) (1 / 6)

def Example12NoiseTarget : Prop :=
  KernelSpanned [(3, 5), (5, 3), (16, 15), (24, 23)] 51 51 5 15 →
    GridNoiseTarget [(3, 5), (5, 3), (16, 15), (24, 23)] 51 51 5 15 (0, 0) (24, 23) (1 / 6)

/-- The six directions of the counterexample, and the partition `I` (marked `1`) / `J` (marked `2`). -/
def S914 : List (ℕ × ℤ) := [(0, 1), (2, 1), (1, 3), (1, 0), (3, -1), (1, -6)]
def partition914 : Fin 6 → Fin 3 := ![2, 2, 2, 1, 1, 2]

/-- Sum of the directions marked `c`. -/
def markedSum (S : List (ℕ × ℤ)) (σ : Fin 6 → Fin 3) (c : Fin 3) : ℤ × ℤ :=
  ((List.finRange 6).map fun i => if σ i = c then (((S.getD i (0, 0)).1 : ℤ), (S.getD i (0, 0)).2) else (0, 0)).sum

/-- The counterexample. (a) `S` is an even simple cycle with the partition `I/J`: the only pairs of disjoint subsets
with equal sums are `∅/∅`, `I/J`, `J/I`. (b) `S` is valid for 9 × 14: `h = 8 < 9`, `k = 12 < 14`. (c) `w = (0,1)`,
which is `u(J') - u(I')` for `J' = {(0,1)} ⊆ J`, `I' = ∅`, has `|w₁| = 0 < 9 - 8` and `|w₂| = 1 < 14 - 12`.
(d) Every binary image on the grid is determined by its line sums in the six directions. -/
def NecessityCounterexample : Prop :=
  (∀ σ : Fin 6 → Fin 3, markedSum S914 σ 1 = markedSum S914 σ 2 →
      σ = 0 ∨ σ = partition914 ∨ σ = fun i => if partition914 i = 1 then 2 else 1) ∧
  (S914.map (fun d => d.1)).sum = 8 ∧ (S914.map (fun d => d.2.natAbs)).sum = 12 ∧
  ((0 : ℤ), (1 : ℤ)) = markedSum S914 ![1, 0, 0, 0, 0, 0] 1 - markedSum S914 0 1 ∧
  (∀ x x' : ℕ × ℕ → ℤ, IsBinary x → IsBinary x' → OnGrid 9 14 x → OnGrid 9 14 x' →
    (∀ v ∈ S914, ∀ t, lineSum 9 14 v t (fun z => (x z : ℝ)) = lineSum 9 14 v t (fun z => (x' z : ℝ))) → x = x')

end XrayMath.Rounding
