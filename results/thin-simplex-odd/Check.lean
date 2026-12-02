import Mathlib

/-! Kurylenko, Conjecture 1.6. The group argument is applied directly to characters
of the homogenized ambient integer lattice; no quotient presentation is required. -/
namespace ThinSimplex
open Finset Matrix
open scoped BigOperators
noncomputable section

/-- A cover by character kernels forces a trivial product with odd support. -/
theorem odd_trivial_product {G I : Type*} [Monoid G] [Fintype I]
    (χ : I → G →* ℂ) (cover : ∀ x : G, ∃ i, χ i x = 1) :
    ∃ s : Finset I, Odd s.card ∧ ∏ i ∈ s, χ i = 1 := by
  classical
  let P (s : Finset I) := ∏ i ∈ s, χ i
  let a : (G →* ℂ) →₀ ℂ := ∑ s : Finset I, Finsupp.single (P s) ((-1 : ℂ) ^ s.card)
  have ha : a = 0 := by
    apply (linearIndependent_iff_injective_finsuppLinearCombination.mp
      (linearIndependent_monoidHom G ℂ))
    ext x
    simp only [a, map_sum, Finsupp.linearCombination_single, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, map_zero, Pi.zero_apply]
    obtain ⟨i, hi⟩ := cover x
    have hz : ∏ j, (1 - χ j x) = 0 := Finset.prod_eq_zero (mem_univ i) (by simp [hi])
    rw [Finset.prod_sub (fun _ => (1 : ℂ)) (fun j => χ j x) univ] at hz
    simpa [P] using hz
  by_contra! hn
  let T := (univ : Finset (Finset I)).filter fun s => P s = 1
  have he (s) (hs : s ∈ T) : Even (s : Finset I).card := by
    rw [← Nat.not_odd_iff_even]
    exact fun ho => hn s ho (mem_filter.mp hs).2
  have h0 := DFunLike.congr_fun ha (1 : G →* ℂ)
  have hsum : (∑ s ∈ T, (-1 : ℂ) ^ s.card) = 0 := by
    simpa [a, T, Finset.sum_filter, Finsupp.single_apply, eq_comm] using h0
  have hcard : (T.card : ℂ) = 0 := by
    calc
      (T.card : ℂ) = ∑ _s ∈ T, (1 : ℂ) := by simp
      _ = ∑ s ∈ T, (-1 : ℂ) ^ s.card := sum_congr rfl fun s hs => ((he s hs).neg_one_pow).symm
      _ = 0 := hsum
  have hem : (∅ : Finset I) ∈ T := by simp [T, P]
  exact (Finset.card_ne_zero_of_mem hem) (by exact_mod_cast hcard)

#print axioms odd_trivial_product

private def phase (t : ℝ) : ℂ := Complex.exp (t * (2 * Real.pi * Complex.I))

private theorem phase_add (t u : ℝ) : phase (t + u) = phase t * phase u := by
  simp [phase, add_mul, Complex.exp_add]

private theorem phase_one (t : ℝ) : phase t = 1 ↔ ∃ z : ℤ, (z : ℝ) = t := by
  rw [phase, Complex.exp_eq_one_iff]
  have hp : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, by exact_mod_cast (mul_right_cancel₀ hp hz).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, by simp⟩

private theorem phase_sum {I : Type*} (s : Finset I) (f : I → ℝ) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | insert i s hi ih => simp [hi, phase_add, ih]

variable {I : Type*} [Fintype I] [DecidableEq I]

private def realMatrix (B : Matrix I I ℤ) := B.map ((↑) : ℤ → ℝ)
private def realVec (y : I → ℤ) := fun j => (y j : ℝ)

/-- No integral point is a linear combination of the columns with every
coefficient strictly between zero and one. -/
def BoxThin (B : Matrix I I ℤ) : Prop :=
  ¬ ∃ (t : I → ℝ) (y : I → ℤ), (∀ i, 0 < t i ∧ t i < 1) ∧
    (B.map ((↑) : ℤ → ℝ)) *ᵥ t = fun j => (y j : ℝ)

private def rowChar (A : Matrix I I ℝ) (i : I) : Multiplicative (I → ℤ) →* ℂ where
  toFun y := phase ((A *ᵥ realVec y.toAdd) i)
  map_one' := by simp [realVec, phase, Matrix.mulVec, dotProduct]
  map_mul' x y := by
    have h : realVec (x * y).toAdd = realVec x.toAdd + realVec y.toAdd := by
      ext j
      simp [realVec]
    simp only [h, Matrix.mulVec_add, Pi.add_apply, phase_add]

private theorem row_cover (B : Matrix I I ℤ) (hdet : (realMatrix B).det ≠ 0)
    (thin : BoxThin B) (x : Multiplicative (I → ℤ)) :
    ∃ i, rowChar (realMatrix B)⁻¹ i x = 1 := by
  let A := realMatrix B
  let t := A⁻¹ *ᵥ realVec x.toAdd
  have ht : A *ᵥ t = realVec x.toAdd := by
    rw [show A *ᵥ t = (A * A⁻¹) *ᵥ realVec x.toAdd from mulVec_mulVec ..,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  by_contra! hn
  apply thin
  refine ⟨fun i => Int.fract (t i), x.toAdd - B *ᵥ (fun i => ⌊t i⌋), ?_, ?_⟩
  · intro i
    refine ⟨lt_of_le_of_ne (Int.fract_nonneg _) ?_, Int.fract_lt_one _⟩
    intro hz
    exact hn i ((phase_one _).mpr ((Int.fract_eq_zero_iff.mp hz.symm)))
  · change A *ᵥ (t - realVec (fun i => ⌊t i⌋)) = _
    rw [mulVec_sub, ht]
    ext j
    simp [A, realMatrix, realVec, Matrix.mulVec, dotProduct]

/-- For some odd subset of the columns, an integer row vector takes exactly
the values of its indicator on those columns. -/
theorem box_indicator (B : Matrix I I ℤ) (hdet : (B.map ((↑) : ℤ → ℝ)).det ≠ 0)
    (thin : BoxThin B) :
    ∃ (s : Finset I) (w : I → ℤ), Odd s.card ∧
      ∀ k, (∑ j, w j * B j k) = if k ∈ s then 1 else 0 := by
  classical
  let A := realMatrix B
  obtain ⟨s, hs, hχ⟩ := odd_trivial_product (rowChar A⁻¹) (row_cover B hdet thin)
  have integral (j : I) : ∃ z : ℤ, (z : ℝ) = ∑ i ∈ s, A⁻¹ i j := by
    have hx := DFunLike.congr_fun hχ (Multiplicative.ofAdd (Pi.single j (1 : ℤ)))
    have he : realVec (Pi.single j (1 : ℤ)) = Pi.single j (1 : ℝ) := by
      ext k
      by_cases h : j = k <;> simp [realVec, h]
    apply (phase_one _).mp
    rw [phase_sum]
    simpa [rowChar, he, Matrix.mulVec_single_one] using hx
  choose w hw using integral
  refine ⟨s, w, hs, fun k => ?_⟩
  have hr : (∑ j, (w j : ℝ) * A j k) = if k ∈ s then 1 else 0 := by
    simp_rw [hw, Finset.sum_mul]
    rw [Finset.sum_comm]
    change (∑ i ∈ s, (A⁻¹ * A) i k) = _
    rw [nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)]
    simp [Matrix.one_apply]
  change (∑ j, (w j : ℝ) * (B j k : ℝ)) = _ at hr
  split_ifs at hr ⊢ <;> exact_mod_cast hr

#print axioms box_indicator

/-- Row zero is height; the remaining rows are the spatial coordinates. -/
def liftVertices {d : ℕ} (v : Fin (d+1) → Fin d → ℤ) : Matrix (Fin (d+1)) (Fin (d+1)) ℤ :=
  fun j k => Fin.cases 1 (fun r => v k r) j

/-- Both adjacent integer levels are attained by a nonconstant integral affine functional. -/
def WidthOne {d : ℕ} (v : Fin (d+1) → Fin d → ℤ) : Prop :=
  ∃ (u : Fin d → ℤ) (b : ℤ), u ≠ 0 ∧
    Set.range (fun k => b + u ⬝ᵥ v k) = ({0, 1} : Set ℤ)

/-- Conjecture 1.6 for actual lattice vertices and the open lifted parallelepiped. -/
theorem odd_thin_simplex_width_one {d : ℕ} (hd : Odd d) (v : Fin (d+1) → Fin d → ℤ)
    (independent : ((liftVertices v).map ((↑) : ℤ → ℝ)).det ≠ 0)
    (thin : BoxThin (liftVertices v)) : WidthOne v := by
  classical
  obtain ⟨s, w, hs, hw⟩ := box_indicator _ independent thin
  have hval (k) : w 0 + (fun r => w r.succ) ⬝ᵥ v k = if k ∈ s then 1 else 0 := by
    simpa [Fin.sum_univ_succ, liftVertices, dotProduct] using hw k
  obtain ⟨p, hp⟩ : s.Nonempty := by
    by_contra! he
    simp_all
  obtain ⟨q, hq⟩ : ∃ q, q ∉ s := by
    by_contra! hf
    have heq : s = univ := eq_univ_of_forall hf
    simp [heq] at hs
    obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := hd
    omega
  have hp1 := hval p
  have hq0 := hval q
  simp only [hp, ite_true] at hp1
  simp only [hq, ite_false] at hq0
  refine ⟨fun r => w r.succ, w 0, ?_, ?_⟩
  · intro hu
    rw [hu, zero_dotProduct, add_zero] at hp1 hq0
    omega
  · ext z
    constructor
    · rintro ⟨k, rfl⟩
      dsimp only
      rw [hval]
      split_ifs <;> simp
    · intro hz
      rcases hz with hz | hz
      · exact ⟨q, hq0.trans hz.symm⟩
      · exact ⟨p, hp1.trans (Set.mem_singleton_iff.mp hz).symm⟩

#print axioms odd_thin_simplex_width_one

/-- The difference of the largest and smallest vertex heights in direction u. -/
def directionalWidth {d : ℕ} (v : Fin (d+1) → Fin d → ℤ) (u : Fin d → ℤ) : ℤ :=
  univ.sup' univ_nonempty (fun k => u ⬝ᵥ v k) -
    univ.inf' univ_nonempty (fun k => u ⬝ᵥ v k)

private theorem width_lower_bound {d : ℕ} (v : Fin (d+1) → Fin d → ℤ)
    (independent : ((liftVertices v).map ((↑) : ℤ → ℝ)).det ≠ 0)
    (u : Fin d → ℤ) (hu : u ≠ 0) : 1 ≤ directionalWidth v u := by
  let f := fun k => u ⬝ᵥ v k
  let hi := univ.sup' univ_nonempty f
  let lo := univ.inf' univ_nonempty f
  change 1 ≤ hi - lo
  by_contra! hn
  have hc (k) : f k = lo := by
    have h1 : lo ≤ f k := inf'_le f (mem_univ k)
    have h2 : f k ≤ hi := le_sup' f (mem_univ k)
    omega
  let w : Fin (d+1) → ℤ := Fin.cons (-lo) u
  let A := realMatrix (liftVertices v)
  have hw : realVec w ᵥ* A = 0 := by
    ext k
    have heq : (∑ j, w j * liftVertices v j k) = 0 := by
      simpa [w, Fin.sum_univ_succ, liftVertices, f, dotProduct, sub_eq_add_neg, add_comm] using sub_eq_zero.mpr (hc k)
    change (∑ j, (w j : ℝ) * (liftVertices v j k : ℝ)) = 0
    exact_mod_cast heq
  have hz : realVec w = 0 := by
    have hh := congrArg (fun t => t ᵥ* A⁻¹) hw
    simpa only [vecMul_vecMul, mul_nonsing_inv A (isUnit_iff_ne_zero.mpr independent),
      vecMul_one, zero_vecMul] using hh
  apply hu
  ext j
  have := congrFun hz j.succ
  change (u j : ℝ) = 0 at this
  exact_mod_cast this

/-- The literal minimum over all nonzero integral linear functionals is one. -/
theorem kurylenko_1_6 {d : ℕ} (hd : Odd d) (v : Fin (d+1) → Fin d → ℤ)
    (independent : ((liftVertices v).map ((↑) : ℤ → ℝ)).det ≠ 0)
    (thin : BoxThin (liftVertices v)) :
    IsLeast {m : ℤ | ∃ u : Fin d → ℤ, u ≠ 0 ∧ directionalWidth v u = m} 1 := by
  obtain ⟨u, b, hu, h⟩ := odd_thin_simplex_width_one hd v independent thin
  refine ⟨⟨u, hu, le_antisymm ?_ (width_lower_bound v independent u hu)⟩, ?_⟩
  · have bounds (k) : -b ≤ u ⬝ᵥ v k ∧ u ⬝ᵥ v k ≤ 1-b := by
      have hmem : b + u ⬝ᵥ v k ∈ Set.range (fun i => b + u ⬝ᵥ v i) := ⟨k, rfl⟩
      rw [h] at hmem
      rcases hmem with h0 | h1
      · omega
      · rw [Set.mem_singleton_iff] at h1
        omega
    have hlo := (le_inf'_iff (s := univ) (H := univ_nonempty) (fun k => u ⬝ᵥ v k)).mpr
      (fun k _ => (bounds k).1)
    have hhi := (sup'_le_iff (s := univ) (H := univ_nonempty) (fun k => u ⬝ᵥ v k)).mpr
      (fun k _ => (bounds k).2)
    unfold directionalWidth
    omega
  · rintro _ ⟨w, hw, rfl⟩
    exact width_lower_bound v independent w hw

#print axioms kurylenko_1_6
end
end ThinSimplex
