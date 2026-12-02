/-
  Check.lean — results/daxm-dilatation-from-equilibrium (lead EXP-02).

  Discrete core of "white-beam DAXM + equilibrium + a free surface determine the dilatation".

  Voxels are the vertices of a graph `G` (face adjacency of the voxels whose face equations are used).
  In a cubic (or isotropic) crystal the only unknown is the pressure `p = K θ`, and the face-difference
  (finite-volume) form of div σ = 0 is `p w - p v = g v w` on every face `v ~ w`, with face data `g`
  computed from the measured deviatoric strain.  A free-surface voxel, or a voxel with an energy scan,
  is an anchor: `p a = b a` with `b` known.

  Proved here (plain mathlib vocabulary):
  * `solvesFaces_iff`        : the solution set is one solution plus the functions that are constant on
                               every connected component;
  * `unique_iff`             : the anchored problem has at most one solution iff every vertex is connected
                               to an anchor (given one solution, the "only if" builds a second one);
  * `ls_unique_iff`          : the same statement for the least-squares functional actually used on noisy
                               data (face misfits plus anchor misfits): the minimiser is unique iff every
                               vertex is connected to an anchor;
  * `symbol_bound`           : the pointwise Fourier-symbol inequality behind the periodic-grid contraction
                               |p̂(ξ)|² ≤ (2/3)‖ŝ(ξ)‖² of the least-squares estimator (Parseval is on paper);
  * `column_green`, `collocated_null`, `face_column_inverse`, `cube_unique` : small instances checked by
                               kernel computation.
-/
import Mathlib

open Finset

namespace DaxmEquilibrium

variable {V : Type*}

/-- `p` satisfies the face-difference equations `p w - p v = g v w` on every edge `v ~ w`. -/
def SolvesFaces (G : SimpleGraph V) (g : V → V → ℝ) (p : V → ℝ) : Prop :=
  ∀ v w, G.Adj v w → p w - p v = g v w

/-- `p` takes the prescribed values `b` on the anchor set `A`. -/
def Anchored (A : Set V) (b : V → ℝ) (p : V → ℝ) : Prop :=
  ∀ a ∈ A, p a = b a

/-- Every vertex is connected (by a path of faces) to at least one anchor. -/
def EveryVertexAnchored (G : SimpleGraph V) (A : Set V) : Prop :=
  ∀ v, ∃ a ∈ A, G.Reachable v a

/-- A function with equal values across every edge is constant on connected components. -/
theorem const_of_reachable {G : SimpleGraph V} {f : V → ℝ}
    (hf : ∀ v w, G.Adj v w → f v = f w) {u v : V} (h : G.Reachable u v) : f u = f v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hA _ ih => exact (hf _ _ hA).trans ih

/-- Structure of the solution set: given one solution `p`, the solutions are exactly the `q` with
`q - p` constant on every connected component. -/
theorem solvesFaces_iff {G : SimpleGraph V} {g : V → V → ℝ} {p q : V → ℝ}
    (hp : SolvesFaces G g p) :
    SolvesFaces G g q ↔ ∀ u v, G.Reachable u v → q u - p u = q v - p v := by
  constructor
  · intro hq u v h
    refine const_of_reachable (f := fun x => q x - p x) ?_ h
    intro v w hvw
    have h1 := hq v w hvw
    have h2 := hp v w hvw
    linarith
  · intro h v w hvw
    have h1 := h v w hvw.reachable
    have h2 := hp v w hvw
    linarith

/-- Uniqueness: if every vertex reaches an anchor, two anchored solutions coincide. -/
theorem unique_of_everyVertexAnchored {G : SimpleGraph V} {g : V → V → ℝ} {A : Set V}
    {b : V → ℝ} {p q : V → ℝ} (hp : SolvesFaces G g p) (hpa : Anchored A b p)
    (hq : SolvesFaces G g q) (hqa : Anchored A b q) (hA : EveryVertexAnchored G A) : p = q := by
  funext v
  obtain ⟨a, ha, hva⟩ := hA v
  have h0 := (solvesFaces_iff hp).1 hq v a hva
  have h1 := hpa a ha
  have h2 := hqa a ha
  linarith

/-- Non-uniqueness: if some vertex `u` reaches no anchor, adding `1` on the component of `u` gives a
second anchored solution. -/
theorem exists_other_solution {G : SimpleGraph V} {g : V → V → ℝ} {A : Set V} {b : V → ℝ}
    {p : V → ℝ} (hp : SolvesFaces G g p) (hpa : Anchored A b p) (u : V)
    (hu : ∀ a ∈ A, ¬ G.Reachable u a) :
    ∃ q, SolvesFaces G g q ∧ Anchored A b q ∧ q u ≠ p u := by
  classical
  refine ⟨fun v => p v + (if G.Reachable u v then 1 else 0), ?_, ?_, ?_⟩
  · intro v w hvw
    have hiff : G.Reachable u v ↔ G.Reachable u w :=
      ⟨fun h => h.trans hvw.reachable, fun h => h.trans hvw.symm.reachable⟩
    have h2 := hp v w hvw
    by_cases h : G.Reachable u v
    · have h' : G.Reachable u w := hiff.1 h
      simp only [h, h', ite_true]
      linarith
    · have h' : ¬ G.Reachable u w := fun hw => h (hiff.2 hw)
      simp only [h, h', ite_false]
      linarith
  · intro a ha
    simp only [hu a ha, ite_false, add_zero]
    exact hpa a ha
  · simp

/-- The anchored face-difference problem has a unique solution iff every vertex is connected to an
anchor (stated relative to one existing solution `p`). -/
theorem unique_iff {G : SimpleGraph V} {g : V → V → ℝ} {A : Set V} {b : V → ℝ} {p : V → ℝ}
    (hp : SolvesFaces G g p) (hpa : Anchored A b p) :
    (∀ q, SolvesFaces G g q → Anchored A b q → q = p) ↔ EveryVertexAnchored G A := by
  constructor
  · intro h v
    by_contra hv
    simp only [not_exists, not_and] at hv
    obtain ⟨q, hq, hqa, hne⟩ := exists_other_solution hp hpa v hv
    exact hne (congrFun (h q hq hqa) v)
  · intro hA q hq hqa
    exact (unique_of_everyVertexAnchored hp hpa hq hqa hA).symm

/-! ### Least squares (the form used on noisy data) -/

section LeastSquares

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Least-squares functional: squared face misfits plus squared anchor misfits. -/
def lsObjective (g : V → V → ℝ) (A : Finset V) (b : V → ℝ) (p : V → ℝ) : ℝ :=
  (∑ v, ∑ w, if G.Adj v w then (p w - p v - g v w) ^ 2 else 0) + ∑ a ∈ A, (p a - b a) ^ 2

/-- The homogeneous quadratic form of the functional. -/
def gradEnergy (A : Finset V) (x : V → ℝ) : ℝ :=
  (∑ v, ∑ w, if G.Adj v w then (x w - x v) ^ 2 else 0) + ∑ a ∈ A, x a ^ 2

theorem sum_mid {ι : Type*} (s : Finset ι) (X P Q R : ι → ℝ)
    (h : ∀ i, X i = (P i + Q i) / 2 - R i / 4) :
    ∑ i ∈ s, X i = ((∑ i ∈ s, P i) + ∑ i ∈ s, Q i) / 2 - (∑ i ∈ s, R i) / 4 := by
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_div, Finset.sum_add_distrib]

theorem lsObjective_midpoint (g : V → V → ℝ) (A : Finset V) (b : V → ℝ) (p q : V → ℝ) :
    lsObjective G g A b (fun v => (p v + q v) / 2) =
      (lsObjective G g A b p + lsObjective G g A b q) / 2 -
        gradEnergy G A (fun v => p v - q v) / 4 := by
  have key : ∀ v w, (if G.Adj v w then ((p w + q w) / 2 - (p v + q v) / 2 - g v w) ^ 2 else 0) =
      ((if G.Adj v w then (p w - p v - g v w) ^ 2 else 0) +
        (if G.Adj v w then (q w - q v - g v w) ^ 2 else 0)) / 2 -
        (if G.Adj v w then ((p w - q w) - (p v - q v)) ^ 2 else 0) / 4 := by
    intro v w
    split_ifs <;> ring
  have keyA : ∀ a, ((p a + q a) / 2 - b a) ^ 2 =
      ((p a - b a) ^ 2 + (q a - b a) ^ 2) / 2 - (p a - q a) ^ 2 / 4 := by
    intro a; ring
  have inner : ∀ v, (∑ w, if G.Adj v w then ((p w + q w) / 2 - (p v + q v) / 2 - g v w) ^ 2 else 0) =
      ((∑ w, if G.Adj v w then (p w - p v - g v w) ^ 2 else 0) +
        ∑ w, if G.Adj v w then (q w - q v - g v w) ^ 2 else 0) / 2 -
        (∑ w, if G.Adj v w then ((p w - q w) - (p v - q v)) ^ 2 else 0) / 4 :=
    fun v => sum_mid _ _ _ _ _ (key v)
  have outer := sum_mid Finset.univ _ _ _ _ inner
  have anch := sum_mid A _ _ _ _ keyA
  simp only [lsObjective, gradEnergy]
  rw [outer, anch]
  ring

theorem gradEnergy_nonneg (A : Finset V) (x : V → ℝ) : 0 ≤ gradEnergy G A x := by
  unfold gradEnergy
  apply add_nonneg
  · apply Finset.sum_nonneg; intro v _
    apply Finset.sum_nonneg; intro w _
    split_ifs <;> positivity
  · apply Finset.sum_nonneg; intro a _; positivity

theorem eq_zero_of_gradEnergy_eq_zero (A : Finset V) (hA : EveryVertexAnchored G (A : Set V))
    (x : V → ℝ) (hx : gradEnergy G A x = 0) : x = 0 := by
  unfold gradEnergy at hx
  have h1 : 0 ≤ ∑ v, ∑ w, (if G.Adj v w then (x w - x v) ^ 2 else 0) := by
    apply Finset.sum_nonneg; intro v _
    apply Finset.sum_nonneg; intro w _
    split_ifs <;> positivity
  have h2 : 0 ≤ ∑ a ∈ A, x a ^ 2 := by
    apply Finset.sum_nonneg; intro a _; positivity
  have hS1 : ∑ v, ∑ w, (if G.Adj v w then (x w - x v) ^ 2 else 0) = 0 := by linarith
  have hS2 : ∑ a ∈ A, x a ^ 2 = 0 := by linarith
  have hedge : ∀ v w, G.Adj v w → x v = x w := by
    intro v w hvw
    have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => Finset.sum_nonneg (fun w _ => by
      split_ifs <;> positivity))).1 hS1 v (Finset.mem_univ v)
    have hw := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => by
      split_ifs <;> positivity)).1 hv w (Finset.mem_univ w)
    simp only [hvw, ite_true] at hw
    have : x w - x v = 0 := by nlinarith [sq_nonneg (x w - x v)]
    linarith
  have hanc : ∀ a ∈ A, x a = 0 := by
    intro a ha
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (x a))).1 hS2 a ha
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  funext v
  obtain ⟨a, ha, hva⟩ := hA v
  rw [const_of_reachable hedge hva]
  exact hanc a ha

/-- If every vertex is connected to an anchor, the least-squares minimiser is unique. -/
theorem ls_unique (g : V → V → ℝ) (A : Finset V) (b : V → ℝ)
    (hA : EveryVertexAnchored G (A : Set V)) {p q : V → ℝ}
    (hp : ∀ r, lsObjective G g A b p ≤ lsObjective G g A b r)
    (hq : ∀ r, lsObjective G g A b q ≤ lsObjective G g A b r) : p = q := by
  have hm := lsObjective_midpoint G g A b p q
  have h1 := hp (fun v => (p v + q v) / 2)
  have h2 := hq (fun v => (p v + q v) / 2)
  have hE := gradEnergy_nonneg G A (fun v => p v - q v)
  have hE0 : gradEnergy G A (fun v => p v - q v) = 0 := by linarith
  have hx := eq_zero_of_gradEnergy_eq_zero G A hA _ hE0
  funext v
  have := congrFun hx v
  simp only [Pi.zero_apply] at this
  linarith

/-- Least-squares uniqueness is equivalent to every vertex being connected to an anchor
(relative to one minimiser `p`). -/
theorem ls_unique_iff (g : V → V → ℝ) (A : Finset V) (b : V → ℝ) {p : V → ℝ}
    (hp : ∀ r, lsObjective G g A b p ≤ lsObjective G g A b r) :
    (∀ q, (∀ r, lsObjective G g A b q ≤ lsObjective G g A b r) → q = p) ↔
      EveryVertexAnchored G (A : Set V) := by
  classical
  constructor
  · intro h u
    by_contra hu
    simp only [not_exists, not_and] at hu
    -- q := p + indicator of the component of u has the same objective value
    set q : V → ℝ := fun v => p v + (if G.Reachable u v then 1 else 0) with hqdef
    have hsame : lsObjective G g A b q = lsObjective G g A b p := by
      unfold lsObjective
      congr 1
      · apply Finset.sum_congr rfl; intro v _
        apply Finset.sum_congr rfl; intro w _
        by_cases hvw : G.Adj v w
        · have hiff : G.Reachable u v ↔ G.Reachable u w :=
            ⟨fun h => h.trans hvw.reachable, fun h => h.trans hvw.symm.reachable⟩
          simp only [hvw, ite_true, hqdef]
          by_cases hv : G.Reachable u v
          · simp [hv, hiff.1 hv]
          · have hw : ¬ G.Reachable u w := fun hw => hv (hiff.2 hw)
            simp [hv, hw]
        · simp [hvw]
      · apply Finset.sum_congr rfl; intro a ha
        have : ¬ G.Reachable u a := hu a (Finset.mem_coe.2 ha)
        simp [hqdef, this]
    have hqmin : ∀ r, lsObjective G g A b q ≤ lsObjective G g A b r := by
      intro r; rw [hsame]; exact hp r
    have := congrFun (h q hqmin) u
    simp [hqdef] at this
  · intro hA q hq
    exact ls_unique G g A b hA hq hp

end LeastSquares

/-! ### The periodic-grid symbol bound

On a periodic grid with spacings `h k`, the least-squares pressure of the face scheme has Fourier symbol
`p̂(ξ) = -(W : ŝ(ξ)) / |u|²` with `u k = 2 sin(ξ k/2)/h k`, `w k = sin(ξ k)/h k` (so `w k² ≤ u k²`) and
`W = w wᵀ + diag(u² - w²)` (derivation in PROOF.md).  The inequality below gives
`|p̂(ξ)|² ≤ (2/3) ‖ŝ(ξ)‖²_F` for deviatoric data, hence by Parseval `‖p - p̄‖ ≤ √(2/3) ‖s - s̄‖`.
`Sre`, `Sim` are the real and imaginary parts of `ŝ(ξ)`. -/

/-- The symbol matrix `W = w wᵀ + diag(u² - w²)`. -/
def symW (u w : Fin 3 → ℝ) (j k : Fin 3) : ℝ :=
  w j * w k + if j = k then u k ^ 2 - w k ^ 2 else 0

theorem symW_frob_le (u w : Fin 3 → ℝ) (huw : ∀ k, w k ^ 2 ≤ u k ^ 2) :
    ∑ j, ∑ k, symW u w j k ^ 2 ≤ (∑ k, u k ^ 2) ^ 2 := by
  have d0 := sub_nonneg.2 (huw 0)
  have d1 := sub_nonneg.2 (huw 1)
  have d2 := sub_nonneg.2 (huw 2)
  simp only [symW, Fin.sum_univ_three, Fin.isValue]
  simp only [show (0 : Fin 3) ≠ 1 from by decide, show (0 : Fin 3) ≠ 2 from by decide,
    show (1 : Fin 3) ≠ 0 from by decide, show (1 : Fin 3) ≠ 2 from by decide,
    show (2 : Fin 3) ≠ 0 from by decide, show (2 : Fin 3) ≠ 1 from by decide, ite_true, ite_false,
    add_zero]
  nlinarith [mul_nonneg (sq_nonneg (w 0)) d1, mul_nonneg (sq_nonneg (w 0)) d2,
    mul_nonneg (sq_nonneg (w 1)) d0, mul_nonneg (sq_nonneg (w 1)) d2,
    mul_nonneg (sq_nonneg (w 2)) d0, mul_nonneg (sq_nonneg (w 2)) d1,
    mul_nonneg d0 d1, mul_nonneg d0 d2, mul_nonneg d1 d2]

theorem symW_trace (u w : Fin 3 → ℝ) : ∑ k, symW u w k k = ∑ k, u k ^ 2 := by
  simp only [symW, ite_true]
  apply Finset.sum_congr rfl; intro k _; ring

/-- Cauchy–Schwarz for a 3×3 contraction. -/
theorem contract_sq_le (D S : Fin 3 → Fin 3 → ℝ) :
    (∑ j, ∑ k, D j k * S j k) ^ 2 ≤ (∑ j, ∑ k, D j k ^ 2) * (∑ j, ∑ k, S j k ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun x => D x.1 x.2) (fun x => S x.1 x.2)
  simpa only [Fintype.sum_prod_type] using h

/-- Pointwise symbol bound for deviatoric data: `|W : S|² ≤ (2/3) |u|⁴ ‖S‖²`, with `S = Sre + i Sim`
traceless. -/
theorem symbol_bound (u w : Fin 3 → ℝ) (huw : ∀ k, w k ^ 2 ≤ u k ^ 2)
    (Sre Sim : Fin 3 → Fin 3 → ℝ) (hre : ∑ k, Sre k k = 0) (him : ∑ k, Sim k k = 0) :
    (∑ j, ∑ k, symW u w j k * Sre j k) ^ 2 + (∑ j, ∑ k, symW u w j k * Sim j k) ^ 2 ≤
      (2 / 3) * (∑ k, u k ^ 2) ^ 2 * (∑ j, ∑ k, (Sre j k ^ 2 + Sim j k ^ 2)) := by
  set t := ∑ k, u k ^ 2 with ht
  -- deviatoric part of W
  set D : Fin 3 → Fin 3 → ℝ := fun j k => symW u w j k - if j = k then t / 3 else 0 with hD
  have hcontr : ∀ S : Fin 3 → Fin 3 → ℝ, ∑ k, S k k = 0 →
      ∑ j, ∑ k, symW u w j k * S j k = ∑ j, ∑ k, D j k * S j k := by
    intro S hS
    simp only [hD, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.mul_sum, hS]
    ring
  have hDfrob : ∑ j, ∑ k, D j k ^ 2 ≤ (2 / 3) * t ^ 2 := by
    have hW := symW_frob_le u w huw
    have htr := symW_trace u w
    have expand : ∑ j, ∑ k, D j k ^ 2 = ∑ j, ∑ k, symW u w j k ^ 2 - t ^ 2 / 3 := by
      simp only [hD]
      have : ∀ j k : Fin 3, (symW u w j k - if j = k then t / 3 else 0) ^ 2 =
          symW u w j k ^ 2 - (if j = k then (2 * (t / 3) * symW u w k k - (t / 3) ^ 2) else 0) := by
        intro j k
        split_ifs with h
        · subst h; ring
        · ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have h3 : ∑ x : Fin 3, 2 * (t / 3) * symW u w x x = 2 * (t / 3) * t := by
        rw [← Finset.mul_sum, htr, ← ht]
      rw [h3]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [expand]
    linarith
  rw [hcontr Sre hre, hcontr Sim him]
  have c1 := contract_sq_le D Sre
  have c2 := contract_sq_le D Sim
  have hsplit : ∑ j, ∑ k, (Sre j k ^ 2 + Sim j k ^ 2) =
      (∑ j, ∑ k, Sre j k ^ 2) + ∑ j, ∑ k, Sim j k ^ 2 := by
    simp only [Finset.sum_add_distrib]
  rw [hsplit]
  have hSre : 0 ≤ ∑ j, ∑ k, Sre j k ^ 2 :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => sq_nonneg _))
  have hSim : 0 ≤ ∑ j, ∑ k, Sim j k ^ 2 :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => sq_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_right hDfrob hSre, mul_le_mul_of_nonneg_right hDfrob hSim]

/-! ### The cubic step: pressure is `K θ` and the deviatoric stress is known pointwise

Cubic stiffness in the crystal frame, acting on a symmetric strain `e`:
`σ_ii = (C11 - C12) e_ii + C12 tr e`, `σ_ij = 2 C44 e_ij` (i ≠ j).  In a grain with orientation `R`
(orthogonal), the sample-frame stiffness is `e ↦ R (C₀ (Rᵀ e R)) Rᵀ`. -/

/-- Cubic stiffness in the crystal frame. -/
def cubicApply (c11 c12 c44 : ℝ) (e : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if i = j then (c11 - c12) * e i i + c12 * Matrix.trace e else 2 * c44 * e i j

/-- The same stiffness rotated by `R`. -/
def cubicRotated (c11 c12 c44 : ℝ) (R e : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  R * cubicApply c11 c12 c44 (R.transpose * e * R) * R.transpose

theorem cubicApply_one (c11 c12 c44 : ℝ) :
    cubicApply c11 c12 c44 1 = (c11 + 2 * c12) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [cubicApply, Matrix.trace, Matrix.one_apply]
    ring_nf
  · simp [cubicApply, Matrix.one_apply, h]

theorem trace_cubicApply (c11 c12 c44 : ℝ) (e : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.trace (cubicApply c11 c12 c44 e) = (c11 + 2 * c12) * Matrix.trace e := by
  simp only [Matrix.trace, Matrix.diag, cubicApply, Matrix.of_apply, Fin.sum_univ_three, ite_true]
  ring

/-- `C : I = (C11 + 2 C12) I = 3K I` in every orientation. -/
theorem cubicRotated_one (c11 c12 c44 : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (h1 : R.transpose * R = 1) (h2 : R * R.transpose = 1) :
    cubicRotated c11 c12 c44 R 1 = (c11 + 2 * c12) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [cubicRotated, Matrix.mul_one, h1, cubicApply_one, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, h2]

/-- `tr (C : e) = 3K tr e` in every orientation; in particular `C` maps deviatoric strain to
deviatoric stress, so `σ = C : e' + K θ I` with `C : e'` traceless and known. -/
theorem trace_cubicRotated (c11 c12 c44 : ℝ) (R e : Matrix (Fin 3) (Fin 3) ℝ)
    (h1 : R.transpose * R = 1) (h2 : R * R.transpose = 1) :
    Matrix.trace (cubicRotated c11 c12 c44 R e) = (c11 + 2 * c12) * Matrix.trace e := by
  rw [cubicRotated, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul,
    trace_cubicApply, Matrix.trace_mul_comm (R.transpose * e) R, ← Matrix.mul_assoc, h2,
    Matrix.one_mul]

/-! ### Instances checked by kernel computation -/

/-- Least-squares matrix of a depth column of five voxels, anchored at the free surface above voxel 0
(unit weights): the grounded path Laplacian. -/
def columnLap : Matrix (Fin 5) (Fin 5) ℤ :=
  !![2, -1, 0, 0, 0; -1, 2, -1, 0, 0; 0, -1, 2, -1, 0; 0, 0, -1, 2, -1; 0, 0, 0, -1, 1]

/-- Its Green function: `min i j + 1`.  With independent noise of unit variance on each face equation,
the variance of the anchored solution at depth `i` is `i + 1`: it grows linearly with depth. -/
def columnGreen : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => (min i.val j.val : ℤ) + 1

theorem column_green : columnLap * columnGreen = 1 := by decide

/-- Collocated (central-difference) scheme on a column of six voxels with the top anchor:
row 0 is the anchor, rows 1–4 are `p (i+1) - p (i-1)`. -/
def collocatedColumn : Matrix (Fin 5) (Fin 6) ℤ :=
  !![1, 0, 0, 0, 0, 0; -1, 0, 1, 0, 0, 0; 0, -1, 0, 1, 0, 0; 0, 0, -1, 0, 1, 0; 0, 0, 0, -1, 0, 1]

/-- The checkerboard (odd voxels) is a non-zero null mode of the collocated scheme. -/
theorem collocated_null : Matrix.mulVec collocatedColumn ![0, 1, 0, 1, 0, 1] = 0 := by decide

/-- Face scheme on the same column: anchor plus the five face differences `p (i+1) - p i`. -/
def faceColumn : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, 0, 0, 0, 0, 0; -1, 1, 0, 0, 0, 0; 0, -1, 1, 0, 0, 0; 0, 0, -1, 1, 0, 0; 0, 0, 0, -1, 1, 0;
    0, 0, 0, 0, -1, 1]

/-- It is invertible over ℤ (explicit inverse: summation from the surface). -/
theorem face_column_inverse :
    faceColumn * (Matrix.of fun i j : Fin 6 => if j.val ≤ i.val then (1 : ℤ) else 0) = 1 := by
  decide

/-- The 2×2×2 voxel block: vertices `Fin 8`, bit 2 = depth layer, faces = one-bit differences. -/
def cube : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun v w => v.val ^^^ w.val = 1 ∨ v.val ^^^ w.val = 2 ∨ v.val ^^^ w.val = 4

theorem cube_everyVertexAnchored : EveryVertexAnchored cube {v | v.val < 4} := by
  have down : ∀ a b : Fin 8, a.val ^^^ b.val = 4 → a ≠ b → cube.Reachable a b := fun a b h hne =>
    ((SimpleGraph.fromRel_adj _ a b).2 ⟨hne, Or.inl (Or.inr (Or.inr h))⟩).reachable
  intro v
  fin_cases v
  · exact ⟨0, by decide, .refl _⟩
  · exact ⟨1, by decide, .refl _⟩
  · exact ⟨2, by decide, .refl _⟩
  · exact ⟨3, by decide, .refl _⟩
  · exact ⟨0, by decide, down 4 0 (by decide) (by decide)⟩
  · exact ⟨1, by decide, down 5 1 (by decide) (by decide)⟩
  · exact ⟨2, by decide, down 6 2 (by decide) (by decide)⟩
  · exact ⟨3, by decide, down 7 3 (by decide) (by decide)⟩

/-- With the four top voxels anchored by the free surface, the face-difference pressure of the
2×2×2 block is unique. -/
theorem cube_unique (g : Fin 8 → Fin 8 → ℝ) (b : Fin 8 → ℝ) (p q : Fin 8 → ℝ)
    (hp : SolvesFaces cube g p) (hpa : Anchored {v | v.val < 4} b p)
    (hq : SolvesFaces cube g q) (hqa : Anchored {v | v.val < 4} b q) : p = q :=
  unique_of_everyVertexAnchored hp hpa hq hqa cube_everyVertexAnchored

end DaxmEquilibrium

#print axioms DaxmEquilibrium.solvesFaces_iff
#print axioms DaxmEquilibrium.unique_iff
#print axioms DaxmEquilibrium.ls_unique_iff
#print axioms DaxmEquilibrium.symbol_bound
#print axioms DaxmEquilibrium.cubicRotated_one
#print axioms DaxmEquilibrium.trace_cubicRotated
#print axioms DaxmEquilibrium.column_green
#print axioms DaxmEquilibrium.collocated_null
#print axioms DaxmEquilibrium.face_column_inverse
#print axioms DaxmEquilibrium.cube_unique
