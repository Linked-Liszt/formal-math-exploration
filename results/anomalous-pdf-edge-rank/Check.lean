import Mathlib

/- Independent upper-triangle coordinates of a real symmetric matrix.
   All factors in the schedule lemmas include concentration. -/
namespace Anomalous
open Matrix
noncomputable section

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}
abbrev Partials (n : ℕ) := Pair n → ℝ
def symmetricMatrix {n} (H : Partials n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => H ⟨(min i j, max i j), min_le_max⟩

theorem symmetricMatrix_isSymm {n} (H : Partials n) : (symmetricMatrix H).IsSymm := by
  ext i j
  simp [symmetricMatrix, Matrix.transpose_apply, min_comm, max_comm]

def mult {n} (p : Pair n) : ℝ := if p.val.1 = p.val.2 then 1 else 2
def dotC (z w : ℂ) : ℝ := z.re*w.re + z.im*w.im
def weights {n k} (z : Fin k → Fin n → ℂ) : Matrix (Fin k) (Pair n) ℝ :=
  fun e p => mult p * dotC (z e p.val.1) (z e p.val.2)
def contrast {n k} (c : Fin n → ℝ) (_positive : ∀ i, 0 < c i)
    (f : Fin k → Fin n → ℂ) : Partials n →ₗ[ℝ] (Fin k → ℝ) :=
  (weights (fun e i => (c i : ℂ) * f e i)).mulVecLin

def symmetricSpace (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {H | H.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' := fun h₁ h₂ => Matrix.IsSymm.add h₁ h₂
  smul_mem' := fun c _ h => Matrix.IsSymm.smul h c

def pack (n : ℕ) : symmetricSpace n ≃ₗ[ℝ] Partials n where
  toFun H p := H.val p.val.1 p.val.2
  invFun H := ⟨symmetricMatrix H, symmetricMatrix_isSymm H⟩
  left_inv H := by
    apply Subtype.ext
    ext i j
    rcases le_total i j with h|h
    · simp [symmetricMatrix, min_eq_left h, max_eq_right h]
    · simpa [symmetricMatrix, min_eq_right h, max_eq_left h] using
        Matrix.IsSymm.apply H.property i j
  right_inv H := by
    funext p
    simp [symmetricMatrix, min_eq_left p.property, max_eq_right p.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def symmetricContrast {n k} (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (f : Fin k → Fin n → ℂ) : symmetricSpace n →ₗ[ℝ] (Fin k → ℝ) :=
  (contrast c hc f).comp (pack n).toLinearMap

theorem dotC_eq_re (z w : ℂ) : dotC z w = (z * (star w)).re := by
  simp [dotC, Complex.mul_re]

-- b is the common baseline. Each measurement changes just one coordinate.
def scan {n k} (b : Fin n → ℂ) (a : Fin k → Fin n) (t : Fin k → ℂ) :=
  fun e i => b i + if i = a e then t e else 0

-- Four coefficient rows, ordered constant, real, imaginary, squared modulus.
def coeff {n} (b : Fin n → ℂ) (a : Fin n) : Matrix (Fin 4) (Pair n) ℝ :=
  fun l p =>
    let i := p.val.1
    let j := p.val.2
    ![mult p * dotC (b i) (b j),
      mult p * ((if i = a then (b j).re else 0) + (if j = a then (b i).re else 0)),
      mult p * ((if i = a then (b j).im else 0) + (if j = a then (b i).im else 0)),
      mult p * (if i = a ∧ j = a then 1 else 0)] l

def features (z : ℂ) : Fin 4 → ℝ := ![1, z.re, z.im, dotC z z]

theorem expandWeight {n k} (b : Fin n → ℂ) (a : Fin k → Fin n) (t : Fin k → ℂ)
    (e : Fin k) (p : Pair n) :
    weights (scan b a t) e p = ∑ l, features (t e) l * coeff b (a e) l p := by
  by_cases hi : p.val.1 = a e <;> by_cases hj : p.val.2 = a e <;>
    simp [weights, scan, features, coeff, dotC, Fin.sum_univ_succ, hi, hj] <;> ring

def energy {k} (t : Fin k → ℂ) : Matrix (Fin k) (Fin 4) ℝ := fun e => features (t e)

theorem oneEdge {n k} (b : Fin n → ℂ) (a : Fin n) (t : Fin k → ℂ) :
    weights (scan b (fun _ => a) t) = energy t * coeff b a := by
  ext e p
  exact expandWeight b _ t e p

-- Sampling test using four specified energies, with no assumption on n.
theorem injective_of_minor {k} {D : Type} [Fintype D] [DecidableEq D]
    (F : Matrix (Fin k) D ℝ) (r : D → Fin k) (h : (F.submatrix r id).det ≠ 0) :
    Function.Injective F.mulVec := by
  intro x y hxy
  apply Matrix.mulVec_injective_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero h)
  exact congrArg (fun v : Fin k → ℝ => v ∘ r) hxy

theorem compressedRankKernel {n k} {D : Type} [Fintype D] [DecidableEq D]
    (F : Matrix (Fin k) D ℝ) (B : Matrix D (Pair n) ℝ) (r : D → Fin k)
    (h : (F.submatrix r id).det ≠ 0) :
    (F*B).rank = B.rank ∧ LinearMap.ker (F*B).mulVecLin = LinearMap.ker B.mulVecLin := by
  have hinj := injective_of_minor F r h
  constructor
  · rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
        Matrix.mulVecLin_mul, LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective F.mulVecLin hinj _).finrank_eq.symm
  · ext H
    change (F*B) *ᵥ H = 0 ↔ B *ᵥ H = 0
    rw [← Matrix.mulVec_mulVec]
    exact ⟨fun h0 => hinj (by simpa using h0), fun h0 => by simp [h0]⟩

theorem oneEdgeRankKernel {n k} (b : Fin n → ℂ) (a : Fin n) (t : Fin k → ℂ)
    (r : Fin 4 → Fin k) (h : ((energy t).submatrix r id).det ≠ 0) :
    let W := weights (scan b (fun _ => a) t)
    W.rank = (coeff b a).rank ∧ LinearMap.ker W.mulVecLin = LinearMap.ker (coeff b a).mulVecLin := by
  dsimp only
  rw [oneEdge]
  exact compressedRankKernel _ _ r h


-- Reusable nonvanishing-minor test; d is the structural upper bound.
theorem rankAtCap {n k d} (W : Matrix (Fin k) (Pair n) ℝ) (bound : W.rank ≤ d)
    (r : Fin d → Fin k) (p : Fin d → Pair n) (h : (W.submatrix r p).det ≠ 0) :
    W.rank = d := by
  have hl := W.rank_submatrix_le r p
  rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hl
  omega

def realScan {n k} (b : Fin n → ℂ) (a : Fin k → Fin n) (t : Fin k → ℝ) :=
  scan b a (fun e => (t e : ℂ))

def realEnergy {k} (t : Fin k → ℝ) : Matrix (Fin k) (Fin 3) ℝ := fun e => ![1, t e, (t e)^2]

theorem realOneEdge {n k} (b : Fin n → ℂ) (a : Fin n) (t : Fin k → ℝ) :
    weights (realScan b (fun _ => a) t) =
    (realEnergy t) *
    ((coeff b a).submatrix ![0,1,3] id) := by
  ext e p
  rw [show weights (realScan b (fun _ => a) t) e p = _ from
    expandWeight b (fun _ => a) (fun e => (t e : ℂ)) e p]
  simp [realEnergy, features, dotC, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix, sq]

theorem realOneEdgeRankKernel {n k} (b : Fin n → ℂ) (a : Fin n) (t : Fin k → ℝ)
    (r : Fin 3 → Fin k)
    (h : ((realEnergy t).submatrix r id).det ≠ 0) :
    let W := weights (realScan b (fun _ => a) t)
    let B := (coeff b a).submatrix ![0,1,3] id
    W.rank = B.rank ∧ LinearMap.ker W.mulVecLin = LinearMap.ker B.mulVecLin := by
  dsimp only
  rw [realOneEdge]
  exact compressedRankKernel _ _ r h

-- Local feature rows for several edges. The constant row is shared.
def severalB {n s} (b : Fin n → ℂ) (atoms : Fin s → Fin n) :
    Matrix (Unit ⊕ Fin s × Fin 3) (Pair n) ℝ :=
  Sum.elim (fun _ p => mult p * dotC (b p.val.1) (b p.val.2))
    (fun u => coeff b (atoms u.1) u.2.succ)

def severalF {k s} (a : Fin k → Fin s) (t : Fin k → ℂ) :
    Matrix (Fin k) (Unit ⊕ Fin s × Fin 3) ℝ := fun e =>
  Sum.elim (fun _ => 1) (fun u => if a e = u.1 then features (t e) u.2.succ else 0)

theorem severalEdges {n k s} (b : Fin n → ℂ) (atoms : Fin s → Fin n)
    (a : Fin k → Fin s) (t : Fin k → ℂ) :
    weights (scan b (atoms ∘ a) t) = severalF a t * severalB b atoms := by
  ext e p
  rw [Matrix.mul_apply, expandWeight]
  simp [severalF, severalB, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fin.sum_univ_succ, features, coeff, ite_mul]

-- The cap min(#partials,1+3s) is sharp for proper edge sets (and for n ≤ 4).
theorem severalComplexRank {n k s} (b : Fin n → ℂ) (atoms : Fin s → Fin n)
    (a : Fin k → Fin s) (t : Fin k → ℂ)
    (d : ℕ) (hd : d = min (Fintype.card (Pair n)) (1+3*s))
    (r : Fin d → Fin k) (p : Fin d → Pair n)
    (h : ((weights (scan b (atoms ∘ a) t)).submatrix r p).det ≠ 0) :
    (weights (scan b (atoms ∘ a) t)).rank = d := by
  apply rankAtCap _ _ r p h
  rw [hd]
  apply le_min (Matrix.rank_le_card_width _)
  rw [severalEdges]
  apply (Matrix.rank_mul_le_left _ _).trans
  simpa [Nat.mul_comm] using Matrix.rank_le_card_width (severalF a t)

def realB {n s} (b : Fin n → ℂ) (atoms : Fin s → Fin n) :
    Matrix (Unit ⊕ Fin s × Fin 2) (Pair n) ℝ :=
  Sum.elim (fun _ p => mult p * dotC (b p.val.1) (b p.val.2))
    (fun u => coeff b (atoms u.1) (![1,3] u.2))

def realF {k s} (a : Fin k → Fin s) (t : Fin k → ℝ) :
    Matrix (Fin k) (Unit ⊕ Fin s × Fin 2) ℝ := fun e =>
  Sum.elim (fun _ => 1) (fun u => if a e = u.1 then ![t e, (t e)^2] u.2 else 0)

theorem severalRealEdges {n k s} (b : Fin n → ℂ) (atoms : Fin s → Fin n)
    (a : Fin k → Fin s) (t : Fin k → ℝ) :
    weights (realScan b (atoms ∘ a) t) = realF a t * realB b atoms := by
  ext e p
  rw [Matrix.mul_apply, realScan, expandWeight]
  simp [realF, realB, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fin.sum_univ_succ, features, coeff, ite_mul, dotC, sq]

theorem severalRealRank {n k s} (b : Fin n → ℂ) (atoms : Fin s → Fin n)
    (a : Fin k → Fin s) (t : Fin k → ℝ)
    (d : ℕ) (hd : d = min (Fintype.card (Pair n)) (1+2*s))
    (r : Fin d → Fin k) (p : Fin d → Pair n)
    (h : ((weights (realScan b (atoms ∘ a) t)).submatrix r p).det ≠ 0) :
    (weights (realScan b (atoms ∘ a) t)).rank = d := by
  apply rankAtCap _ _ r p h
  rw [hd]
  apply le_min (Matrix.rank_le_card_width _)
  rw [severalRealEdges]
  apply (Matrix.rank_mul_le_left _ _).trans
  simpa [Nat.mul_comm] using Matrix.rank_le_card_width (realF a t)


theorem severalComplexKernel {n k s} (b : Fin n → ℂ) (atoms : Fin s → Fin n)
    (a : Fin k → Fin s) (t : Fin k → ℂ) (r : Unit ⊕ Fin s × Fin 3 → Fin k)
    (h : ((severalF a t).submatrix r id).det ≠ 0) :
    LinearMap.ker (weights (scan b (atoms ∘ a) t)).mulVecLin =
    LinearMap.ker (severalB b atoms).mulVecLin := by
  rw [severalEdges]
  exact (compressedRankKernel _ _ r h).2

theorem severalRealKernel {n k s} (b : Fin n → ℂ) (atoms : Fin s → Fin n)
    (a : Fin k → Fin s) (t : Fin k → ℝ) (r : Unit ⊕ Fin s × Fin 2 → Fin k)
    (h : ((realF a t).submatrix r id).det ≠ 0) :
    LinearMap.ker (weights (realScan b (atoms ∘ a) t)).mulVecLin =
    LinearMap.ker (realB b atoms).mulVecLin := by
  rw [severalRealEdges]
  exact (compressedRankKernel _ _ r h).2

-- With a real baseline the constant row is already in the span of n linear rows.
def linRow {n} (b : Fin n → ℝ) (i : Fin n) (p : Pair n) : ℝ :=
  (if p.val.1 = i then mult p * b p.val.2 else 0) +
  (if p.val.2 = i then mult p * b p.val.1 else 0)

theorem baselineSum {n} (b : Fin n → ℝ) (p : Pair n) :
    ∑ i, (b i / 2) * linRow b i p = mult p * b p.val.1 * b p.val.2 := by
  simp [linRow, mul_add, mul_ite, Finset.sum_add_distrib]
  ring

def allF {n k} (b : Fin n → ℝ) (a : Fin k → Fin n) (t : Fin k → ℝ) :
    Matrix (Fin k) (Fin n ⊕ Fin n) ℝ := fun e => Sum.elim
  (fun i => b i / 2 + if a e = i then t e else 0)
  (fun i => if a e = i then (t e)^2 else 0)

def allB {n} (b : Fin n → ℝ) : Matrix (Fin n ⊕ Fin n) (Pair n) ℝ :=
  Sum.elim (linRow b) (fun i p => if p.val.1 = i ∧ p.val.2 = i then mult p else 0)

theorem allRealEdges {n k} (b : Fin n → ℝ) (a : Fin k → Fin n) (t : Fin k → ℝ) :
    weights (realScan (fun i => (b i : ℂ)) a t) = allF b a t * allB b := by
  ext e p
  rw [Matrix.mul_apply, realScan, expandWeight]
  simp only [Fintype.sum_sum_type, allF, allB, Sum.elim_inl, Sum.elim_inr,
    add_mul, Finset.sum_add_distrib, baselineSum, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  by_cases hi : p.val.1 = a e <;> by_cases hj : p.val.2 = a e <;>
    simp [features, coeff, Fin.sum_univ_succ, linRow, hi, hj, dotC] <;> ring

theorem allRealRank {n k} (b : Fin n → ℝ) (a : Fin k → Fin n) (t : Fin k → ℝ)
    (d : ℕ) (hd : d = min (Fintype.card (Pair n)) (2*n))
    (r : Fin d → Fin k) (p : Fin d → Pair n)
    (h : ((weights (realScan (fun i => (b i : ℂ)) a t)).submatrix r p).det ≠ 0) :
    (weights (realScan (fun i => (b i : ℂ)) a t)).rank = d := by
  apply rankAtCap _ _ r p h
  rw [hd]
  apply le_min (Matrix.rank_le_card_width _)
  rw [allRealEdges]
  apply (Matrix.rank_mul_le_left _ _).trans
  simpa [two_mul] using Matrix.rank_le_card_width (allF b a t)

-- Four rational unit baselines. A signed four-cycle is invisible on every edge.
def cycle4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,1,-1,0; 1,0,0,-1; -1,0,0,1; 0,-1,1,0]

theorem fourSpeciesInvisible (a : Fin 4) (x : ℝ) :
    let z := fun i : Fin 4 => (1 : ℝ) + if i = a then x else 0
    cycle4.IsSymm ∧ cycle4 0 1 = 1 ∧ dotProduct z (cycle4 *ᵥ z) = 0 := by
  dsimp only
  refine ⟨?_, by norm_num [cycle4], ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · fin_cases a <;> norm_num [dotProduct, Matrix.mulVec, cycle4, Fin.sum_univ_succ]

abbrev ComplexRow (n : ℕ) := Fin n ⊕ (Fin n ⊕ Fin n)

def complexB {n} (b : Fin n → ℂ) : Matrix (ComplexRow n) (Pair n) ℝ :=
  Sum.elim (linRow (fun i => (b i).re)) (Sum.elim (linRow (fun i => (b i).im))
    (fun i p => if p.val.1 = i ∧ p.val.2 = i then mult p else 0))

def complexF {n k} (b : Fin n → ℂ) (a : Fin k → Fin n) (t : Fin k → ℂ) :
    Matrix (Fin k) (ComplexRow n) ℝ := fun e => Sum.elim
  (fun i => (b i).re / 2 + if a e = i then (t e).re else 0) (Sum.elim
  (fun i => (b i).im / 2 + if a e = i then (t e).im else 0)
  (fun i => if a e = i then dotC (t e) (t e) else 0))

theorem allComplexEdges {n k} (b : Fin n → ℂ) (a : Fin k → Fin n) (t : Fin k → ℂ) :
    weights (scan b a t) = complexF b a t * complexB b := by
  ext e p
  rw [Matrix.mul_apply, expandWeight]
  simp only [Fintype.sum_sum_type, complexF, complexB, Sum.elim_inl, Sum.elim_inr,
    add_mul, Finset.sum_add_distrib, baselineSum, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  by_cases hi : p.val.1 = a e <;> by_cases hj : p.val.2 = a e <;>
    simp [features, coeff, Fin.sum_univ_succ, linRow, hi, hj, dotC] <;> ring

-- The sums of v_i L_i and u_i M_i agree by symmetry.
theorem complexDependence {n} (b : Fin n → ℂ) (j : Fin n) (hj : (b j).re ≠ 0) :
    ¬ LinearIndependent ℝ (complexB b).row := by
  intro h
  let g : ComplexRow n → ℝ := Sum.elim (fun i => (b i).im)
    (Sum.elim (fun i => -(b i).re) (fun _ => 0))
  have hg : ∑ i, g i • (complexB b).row i = 0 := by
    ext p
    simp [g, Matrix.row, complexB, linRow, Fintype.sum_sum_type, Finset.sum_apply,
      mul_add, mul_ite, Finset.sum_add_distrib]
    ring
  have hz := Fintype.linearIndependent_iff.mp h g hg (Sum.inr (Sum.inl j))
  simp [g, hj] at hz

theorem allComplexRank {n k} (b : Fin n → ℂ) (a : Fin k → Fin n) (t : Fin k → ℂ)
    (j : Fin n) (hj : (b j).re ≠ 0)
    (d : ℕ) (hd : d = min (Fintype.card (Pair n)) (3*n-1))
    (r : Fin d → Fin k) (p : Fin d → Pair n)
    (h : ((weights (scan b a t)).submatrix r p).det ≠ 0) :
    (weights (scan b a t)).rank = d := by
  apply rankAtCap _ _ r p h
  rw [hd]
  apply le_min (Matrix.rank_le_card_width _)
  rw [allComplexEdges]
  apply (Matrix.rank_mul_le_right _ _).trans
  have hl := complexDependence b j hj
  rw [linearIndependent_iff_card_le_finrank_span, not_le] at hl
  change Module.finrank ℝ (Submodule.span ℝ (Set.range (complexB b).row)) < _ at hl
  rw [Matrix.finrank_span_range_row] at hl
  simp [ComplexRow] at hl
  omega

-- Absolute one-edge coordinates. Choose d inactive factors spanning the
-- inactive complex factors over R and one nonzero inactive diagonal.
def unordered {n} (i j : Fin n) : Pair n := ⟨(min i j, max i j), min_le_max⟩

theorem weight_unordered {n k} (f : Fin k → Fin n → ℂ) (e : Fin k) (i j : Fin n) :
    weights f e (unordered i j) = (if i=j then 1 else 2) * dotC (f e i) (f e j) := by
  rcases le_total i j with h|h
  · simp [weights, unordered, mult, min_eq_left h, max_eq_right h]
  · simp [weights, unordered, mult, min_eq_right h, max_eq_left h, eq_comm,
      dotC, mul_comm]

def absolute {n k} (a : Fin n) (b : Fin n → ℂ) (z : Fin k → ℂ) :=
  fun e i => if i = a then z e else b i

-- With no visible inactive species, only the active diagonal remains.
def selfEnergy {k} (z : Fin k → ℂ) : Matrix (Fin k) (Fin 1) ℝ :=
  fun e _ => dotC (z e) (z e)
def selfRow {n} (a : Fin n) : Matrix (Fin 1) (Pair n) ℝ :=
  fun _ p => if p.val.1 = a ∧ p.val.2 = a then 1 else 0

theorem darkInactive {n k} (a : Fin n) (b : Fin n → ℂ) (z : Fin k → ℂ)
    (hb : ∀ i, i ≠ a → b i = 0) :
    weights (absolute a b z) = selfEnergy z * selfRow a := by
  ext e p
  rw [Matrix.mul_apply, Fin.sum_univ_one]
  by_cases hi : p.val.1 = a <;> by_cases hj : p.val.2 = a <;>
    simp [weights, absolute, selfEnergy, selfRow, mult, dotC, hi, hj, hb]

theorem darkInactiveRankKernel {n k} (a : Fin n) (b : Fin n → ℂ) (z : Fin k → ℂ)
    (hb : ∀ i, i ≠ a → b i = 0) (e : Fin k) (hz : dotC (z e) (z e) ≠ 0) :
    let W := weights (absolute a b z)
    W.rank = 1 ∧ LinearMap.ker W.mulVecLin = LinearMap.ker (selfRow a).mulVecLin := by
  have he : ((selfEnergy z).submatrix (fun _ : Fin 1 => e) id).det ≠ 0 := by
    simpa [Matrix.det_fin_one, selfEnergy] using hz
  have hr := compressedRankKernel (selfEnergy z) (selfRow a) _ he
  dsimp only
  rw [darkInactive a b z hb]
  refine ⟨hr.1.trans ?_, hr.2⟩
  have hm : ((selfRow a).submatrix id (fun _ : Fin 1 => unordered a a)).det ≠ 0 := by
    simp [selfRow, unordered]
  apply rankAtCap _ _ id _ hm
  simpa using (selfRow a).rank_le_card_height

abbrev Mode (d : ℕ) := Unit ⊕ (Unit ⊕ Fin d)
def modePair {n d} (a j : Fin n) (v : Fin d → Fin n) : Mode d → Pair n :=
  Sum.elim (fun _ => unordered j j) (Sum.elim (fun _ => unordered a a)
    (fun l => unordered a (v l)))

def modeMix {n d} (a j : Fin n) (b : Fin n → ℂ) (g : Fin n → Fin d → ℝ) :
    Matrix (Mode d) (Pair n) ℝ := fun l p =>
  let i := p.val.1
  let h := p.val.2
  if i=a ∧ h=a then Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)) l
  else if i=a ∨ h=a then Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
    (fun m => g (if i=a then h else i) m)) l
  else Sum.elim (fun _ => mult p * dotC (b i) (b h) / dotC (b j) (b j))
    (fun _ => 0) l

theorem absoluteModes {n k d} (a j : Fin n) (b : Fin n → ℂ) (z : Fin k → ℂ)
    (v : Fin d → Fin n) (g : Fin n → Fin d → ℝ) (hj : j ≠ a)
    (hn : dotC (b j) (b j) ≠ 0) (hv : ∀ l, a ≠ v l)
    (hg : ∀ i, i ≠ a → ∀ w, dotC w (b i) = ∑ l, g i l * dotC w (b (v l))) :
    let W := weights (absolute a b z)
    W = W.submatrix id (modePair a j v) * modeMix a j b g := by
  dsimp only
  ext e p
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Matrix.submatrix_apply, id_eq,
    modePair, Sum.elim_inl, Sum.elim_inr, weight_unordered]
  by_cases hi : p.val.1 = a <;> by_cases hh : p.val.2 = a
  · simp [weights, absolute, hi, hh, mult, modeMix, hj, hv]
  · have hvr : ∀ l, v l ≠ a := fun l => (hv l).symm
    simp [weights, absolute, hi, hh, Ne.symm hh, mult, modeMix, hj, hv, hvr]
    rw [hg _ hh]
    simp [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  · have hvr : ∀ l, v l ≠ a := fun l => (hv l).symm
    simp [weights, absolute, hi, hh, mult, modeMix, hj, hv, hvr]
    rw [show dotC (b p.val.1) (z e) = dotC (z e) (b p.val.1) by simp [dotC, mul_comm],
      hg _ hi]
    simp [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  · simp [weights, absolute, hi, hh, modeMix, hj, hv]
    field_simp

theorem absoluteRank {n k d} (a j : Fin n) (b : Fin n → ℂ) (z : Fin k → ℂ)
    (v : Fin d → Fin n) (g : Fin n → Fin d → ℝ) (hj : j ≠ a)
    (hn : dotC (b j) (b j) ≠ 0) (hv : ∀ l, a ≠ v l)
    (hg : ∀ i, i ≠ a → ∀ w, dotC w (b i) = ∑ l, g i l * dotC w (b (v l))) :
    let W := weights (absolute a b z)
    W.rank = (W.submatrix id (modePair a j v)).rank := by
  dsimp only
  apply le_antisymm _ (Matrix.rank_submatrix_le _ _ _)
  conv_lhs => rw [absoluteModes a j b z v g hj hn hv hg]
  exact Matrix.rank_mul_le_left _ _


-- A nonsingular small energy matrix gives d+2 absolute modes and the
-- kernel of the explicit mixing matrix, even when four features are redundant.
theorem absoluteRankKernel {n k d} (a j : Fin n) (b : Fin n → ℂ) (z : Fin k → ℂ)
    (v : Fin d → Fin n) (g : Fin n → Fin d → ℝ) (hj : j ≠ a)
    (hn : dotC (b j) (b j) ≠ 0) (hv : ∀ l, a ≠ v l)
    (hg : ∀ i, i ≠ a → ∀ w, dotC w (b i) = ∑ l, g i l * dotC w (b (v l)))
    (r : Mode d → Fin k)
    (h : ((weights (absolute a b z)).submatrix r (modePair a j v)).det ≠ 0) :
    let W := weights (absolute a b z)
    W.rank = d+2 ∧ LinearMap.ker W.mulVecLin = LinearMap.ker (modeMix a j b g).mulVecLin := by
  let W := weights (absolute a b z)
  let E := W.submatrix id (modePair a j v)
  have hE : (E.submatrix r id).det ≠ 0 := h
  constructor
  · rw [absoluteRank a j b z v g hj hn hv hg]
    have lo := E.rank_submatrix_le r id
    rw [Matrix.rank_of_det_ne_zero hE] at lo
    have hi := E.rank_le_card_width
    change E.rank = d+2
    have heq := le_antisymm hi lo
    simp [Mode] at heq
    omega
  · rw [absoluteModes a j b z v g hj hn hv hg]
    ext H
    change (E * modeMix a j b g) *ᵥ H = 0 ↔ modeMix a j b g *ᵥ H = 0
    rw [← Matrix.mulVec_mulVec]
    exact ⟨fun h0 => injective_of_minor E r hE (by simpa using h0), fun h0 => by simp [h0]⟩

-- Ten absolute settings on the first three edges. All inputs are Gaussian integers.
def fourBaseline : Fin 4 → ℂ := ![⟨1,1⟩,⟨2,4⟩,⟨3,2⟩,⟨4,3⟩]
def fourEdge : Fin 10 → Fin 4 := ![0,0,0,0,1,1,1,2,2,2]
def fourOffset : Fin 10 → ℂ := ![0,1,-1,Complex.I,1,-1,Complex.I,1,-1,Complex.I]

set_option maxHeartbeats 4000000 in
theorem fourSpeciesFullRank :
    (weights (scan fourBaseline fourEdge fourOffset)).rank = 10 := by
  suffices h : LinearIndependent ℝ (weights (scan fourBaseline fourEdge fourOffset)).row by
    simpa using h.rank_matrix
  apply Fintype.linearIndependent_iff.mpr
  intro g hg e
  have eqn (p : Pair 4) := congrFun hg p
  have h00 := eqn ⟨(0,0), by decide⟩
  have h01 := eqn ⟨(0,1), by decide⟩
  have h02 := eqn ⟨(0,2), by decide⟩
  have h03 := eqn ⟨(0,3), by decide⟩
  have h11 := eqn ⟨(1,1), by decide⟩
  have h12 := eqn ⟨(1,2), by decide⟩
  have h13 := eqn ⟨(1,3), by decide⟩
  have h22 := eqn ⟨(2,2), by decide⟩
  have h23 := eqn ⟨(2,3), by decide⟩
  have h33 := eqn ⟨(3,3), by decide⟩
  norm_num [Matrix.row, Finset.sum_apply, Fin.sum_univ_succ, weights, scan, fourBaseline,
    fourEdge, fourOffset, mult, dotC] at h00 h01 h02 h03 h11 h12 h13 h22 h23 h33
  fin_cases e
  · change g 0 = 0
    linarith only [h00,h01,h02,h03,h11,h12,h13,h22,h23,h33]
  · change g 1 = 0
    linarith only [h00,h01,h02,h03,h11,h12,h13,h22,h23,h33]
  · change g 2 = 0
    linarith only [h00,h01,h02,h03,h11,h12,h13,h22,h23,h33]
  · change g 3 = 0
    linarith only [h00,h01,h02,h03,h11,h12,h13,h22,h23,h33]
  · change g 4 = 0
    linarith only [h00,h01,h02,h03,h11,h12,h13,h22,h23,h33]
  · change g 5 = 0
    linarith only [h00,h01,h02,h03,h11,h12,h13,h22,h23,h33]
  · change g 6 = 0
    linarith only [h00,h01,h02,h03,h11,h12,h13,h22,h23,h33]
  · change g 7 = 0
    linarith only [h00,h01,h02,h03,h11,h12,h13,h22,h23,h33]
  · change g 8 = 0
    linarith only [h00,h01,h02,h03,h11,h12,h13,h22,h23,h33]
  · change g 9 = 0
    linarith only [h00,h01,h02,h03,h11,h12,h13,h22,h23,h33]

#print axioms fourSpeciesFullRank
#print axioms pack
#print axioms dotC_eq_re
#print axioms symmetricMatrix_isSymm
#print axioms expandWeight
#print axioms oneEdge
#print axioms realOneEdge
#print axioms oneEdgeRankKernel
#print axioms realOneEdgeRankKernel
#print axioms darkInactive
#print axioms darkInactiveRankKernel
#print axioms absoluteModes
#print axioms absoluteRank
#print axioms absoluteRankKernel
#print axioms severalComplexKernel
#print axioms severalRealKernel
#print axioms severalEdges
#print axioms severalRealEdges
#print axioms severalComplexRank
#print axioms severalRealRank
#print axioms allRealEdges
#print axioms allRealRank
#print axioms allComplexEdges
#print axioms allComplexRank
#print axioms fourSpeciesInvisible
end
end Anomalous
