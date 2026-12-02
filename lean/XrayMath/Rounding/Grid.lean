import XrayMath.Rounding.Decoder

/-!
# Grids: from the line-sum equations to the abstract decoder

* `peel_sound`: a peeling certificate (each listed line has exactly one pixel not yet known to vanish) proves that a
  function with zero line sums vanishing at given pixels vanishes on the grid. Certificates are checked by `decide`.
* `kernelSpanned_of_peel`: with the triangular pixels `p i` pinned, a peeling certificate proves the Hajdu–Tijdeman
  statement `KernelSpanned` for the grid.
* `gridTarget_of_kernel`: `KernelSpanned` and `TwoPixel` give `GridTarget`.
-/

namespace XrayMath.Rounding

open Finset

set_option linter.unusedSectionVars false

/-- The pixels of the grid on a line. -/
def lineFinset (M N : ℕ) (d : ℕ × ℤ) (t : ℤ) : Finset (ℕ × ℕ) :=
  (Finset.range M ×ˢ Finset.range N).filter (fun z => (d.1 : ℤ) * z.2 - d.2 * z.1 = t)

theorem lineSum_eq (M N : ℕ) (d : ℕ × ℤ) (t : ℤ) (y : ℕ × ℕ → ℝ) :
    lineSum M N d t y = ∑ z ∈ lineFinset M N d t, y z := rfl

/-- A peeling certificate: `(direction, intercept, pixel)` steps. -/
def peelCheck (M N : ℕ) (S : List (ℕ × ℤ)) : List (ℕ × ℕ) → List ((ℕ × ℤ) × ℤ × (ℕ × ℕ)) → Bool
  | known, [] => decide (∀ z ∈ Finset.range M ×ˢ Finset.range N, z ∈ known)
  | known, (v, t, z) :: rest =>
      decide (v ∈ S) && decide (z ∈ lineFinset M N v t) &&
      decide (∀ w ∈ lineFinset M N v t, w = z ∨ w ∈ known) && peelCheck M N S (z :: known) rest

theorem peel_sound (M N : ℕ) (S : List (ℕ × ℤ)) (d : ℕ × ℕ → ℝ) (hS : ∀ v ∈ S, ∀ t, lineSum M N v t d = 0) :
    ∀ (steps : List ((ℕ × ℤ) × ℤ × (ℕ × ℕ))) (known : List (ℕ × ℕ)), peelCheck M N S known steps = true →
      (∀ z ∈ known, d z = 0) → ∀ z ∈ Finset.range M ×ˢ Finset.range N, d z = 0 := by
  intro steps
  induction steps with
  | nil =>
    intro known h hk z hz
    simp only [peelCheck, decide_eq_true_eq] at h
    exact hk z (h z hz)
  | cons st rest ih =>
    obtain ⟨v, t, z0⟩ := st
    intro known h hk
    simp only [peelCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hv, hz0⟩, hline⟩, hrest⟩ := h
    apply ih (z0 :: known) hrest
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · have hsum := hS v hv t
      rw [lineSum_eq, Finset.sum_eq_single_of_mem z hz0] at hsum
      · exact hsum
      · intro w hw hwz
        rcases hline w hw with h | h
        · exact absurd h hwz
        · exact hk w h
    · exact hk z hz

/-- Sums of the first and of the (absolute) second coordinates of the directions. -/
def sumA : List (ℕ × ℤ) → ℕ
  | [] => 0
  | (a, _) :: S => a + sumA S

def sumB : List (ℕ × ℤ) → ℕ
  | [] => 0
  | (_, b) :: S => b.toNat + (-b).toNat + sumB S

/-- `F_S` lives in the box `[0, h] × [0, k]`. -/
theorem ghostCoeff_zero : ∀ (S : List (ℕ × ℤ)) (z : ℕ × ℕ), (sumA S < z.1 ∨ sumB S < z.2) → ghostCoeff S z = 0
  | [], z, h => by
    simp only [sumA, sumB] at h
    have : z ≠ (0, 0) := by rintro rfl; simp at h
    simp [ghostCoeff, this]
  | (a, b) :: S, z, h => by
    simp only [sumA, sumB] at h
    simp only [ghostCoeff]
    have e1 : (if a ≤ z.1 ∧ b.toNat ≤ z.2 then ghostCoeff S (z.1 - a, z.2 - b.toNat) else 0) = 0 := by
      split_ifs with hc
      · exact ghostCoeff_zero S _ (by simp only; omega)
      · rfl
    have e2 : (if (-b).toNat ≤ z.2 then ghostCoeff S (z.1, z.2 - (-b).toNat) else 0) = 0 := by
      split_ifs with hc
      · exact ghostCoeff_zero S _ (by simp only; omega)
      · rfl
    rw [e1, e2, sub_zero]

/-- Translates whose box fits in the grid vanish outside it. -/
theorem translate_onGrid (S : List (ℕ × ℤ)) (M N w : ℕ) (i : Fin n)
    (hfit : sumA S + (cell w i).1 < M ∧ sumB S + (cell w i).2 < N) :
    OnGrid M N (fun z => translate S w i z) := by
  intro z hz
  show translate S w i z = 0
  unfold translate
  split_ifs with hc
  · exact ghostCoeff_zero S _ (by simp only; omega)
  · rfl

/-- The line sums of a combination of functions. -/
theorem lineSum_comb (M N : ℕ) (v : ℕ × ℤ) (t : ℤ) (d : ℕ × ℕ → ℝ) (c : Fin n → ℝ) (f : Fin n → ℕ × ℕ → ℝ) :
    lineSum M N v t (fun z => d z - ∑ i, c i * f i z) = lineSum M N v t d - ∑ i, c i * lineSum M N v t (f i) := by
  simp only [lineSum_eq, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Triangular pixels let any function be corrected by a combination of the vectors so that it vanishes there. -/
theorem exists_coeffs_vanish {ι : Type*} (g : Fin n → ι → ℤ) (p : Fin n → ι) (hunit : ∀ i, g i (p i) = 1 ∨ g i (p i) = -1)
    (hlater : ∀ i j, i < j → g j (p i) = 0) (d : ι → ℝ) :
    ∃ c : Fin n → ℝ, ∀ i, d (p i) = ∑ j, c j * (g j (p i) : ℝ) := by
  have key : ∀ k, ∃ c : Fin n → ℝ, ∀ i : Fin n, i.val < k → d (p i) = ∑ j, c j * (g j (p i) : ℝ) := by
    intro k
    induction k with
    | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      by_cases hk : k < n
      · set i0 : Fin n := ⟨k, hk⟩
        set r := d (p i0) - ∑ j, c j * (g j (p i0) : ℝ) with hr
        set s : ℝ := (g i0 (p i0) : ℝ) with hs
        have hss : s * s = 1 := by
          rcases hunit i0 with h | h <;> simp [s, h]
        refine ⟨fun j => if j = i0 then c j + s * r else c j, fun i hi => ?_⟩
        have hsplit : ∑ j, (if j = i0 then c j + s * r else c j) * (g j (p i) : ℝ) =
            ∑ j, c j * (g j (p i) : ℝ) + s * r * (g i0 (p i) : ℝ) := by
          have : ∀ j, (if j = i0 then c j + s * r else c j) * (g j (p i) : ℝ) =
              c j * (g j (p i) : ℝ) + (if j = i0 then s * r * (g j (p i) : ℝ) else 0) := by
            intro j; split_ifs <;> ring
          simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hsplit]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · have : g i0 (p i) = 0 := hlater i i0 (by simp [Fin.lt_def, i0]; exact hlt)
          rw [this, hc i hlt]; simp
        · have : i = i0 := Fin.ext heq
          rw [this]
          linear_combination (-1 : ℝ) * hr + (-r) * hss
      · refine ⟨c, fun i hi => hc i ?_⟩
        have := i.isLt; omega
  obtain ⟨c, hc⟩ := key n
  exact ⟨c, fun i => hc i i.isLt⟩

/-- Pinning the triangular pixels and peeling proves the Hajdu–Tijdeman statement for the grid. -/
theorem kernelSpanned_of_peel (S : List (ℕ × ℤ)) (M N w n : ℕ) (lam : ℕ × ℕ)
    (hunit : ∀ i : Fin n, translate S w i (shifted lam w i) = 1 ∨ translate S w i (shifted lam w i) = -1)
    (hlater : ∀ i j : Fin n, i < j → translate S w j (shifted lam w i) = 0)
    (hfit : ∀ i : Fin n, sumA S + (cell w i).1 < M ∧ sumB S + (cell w i).2 < N)
    (hghost : ∀ i : Fin n, ∀ v ∈ S, ∀ t, lineSum M N v t (fun z => (translate S w i z : ℝ)) = 0)
    (steps : List ((ℕ × ℤ) × ℤ × (ℕ × ℕ)))
    (hpeel : peelCheck M N S ((List.finRange n).map (shifted lam w)) steps = true) :
    KernelSpanned S M N w n := by
  intro d hd hS
  obtain ⟨c, hc⟩ := exists_coeffs_vanish (translate S w) (shifted lam w) hunit hlater d
  refine ⟨c, fun z => ?_⟩
  set d' : ℕ × ℕ → ℝ := fun z => d z - ∑ i, c i * (translate S w i z : ℝ)
  have hS' : ∀ v ∈ S, ∀ t, lineSum M N v t d' = 0 := by
    intro v hv t
    rw [lineSum_comb]
    simp [hS v hv t, hghost _ v hv t]
  have hknown : ∀ z ∈ (List.finRange n).map (shifted lam w), d' z = 0 := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    simp only [d', hc i, sub_self]
  have hzero := peel_sound M N S d' hS' steps _ hpeel hknown
  by_cases hz : z.1 < M ∧ z.2 < N
  · have := hzero z (by simp [hz.1, hz.2])
    simp only [d'] at this
    linarith
  · rw [hd z hz]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have := translate_onGrid S M N w i (hfit i) z hz
    simp only at this
    rw [this]; simp

/-- `KernelSpanned` and the two-pixel certificate give the grid statement. -/
theorem gridTarget_of_kernel (S : List (ℕ × ℤ)) (M N w n : ℕ) (lam δ : ℕ × ℕ)
    (hk : KernelSpanned S M N w n)
    (hcert : TwoPixel (translate (n := n) S w) (shifted lam w) (shifted δ w)) :
    GridTarget S M N w n lam δ := by
  intro x hx hxg y hyg hdata
  obtain ⟨c, hc⟩ := hk (fun z => y z - x z) (by
      intro z hz; simp [hyg z hz, hxg z hz]) (by
      intro v hv t
      have := hdata v hv t
      simp only [lineSum_eq, Finset.sum_sub_distrib] at this ⊢
      linarith)
  have hy : y = synth (translate (n := n) S w) x c := by
    funext z
    unfold synth
    linarith [hc z]
  rw [hy]
  exact decodeImage_exact (K := ℝ) hcert hx c

/-- Zero line sums of a translate, reduced to a finite integer check over the lines that meet the grid. -/
theorem ghost_lineSums_of_check (S : List (ℕ × ℤ)) (M N w n : ℕ)
    (hcheck : ∀ i : Fin n, ∀ v ∈ S, ∀ z0 ∈ Finset.range M ×ˢ Finset.range N,
      ∑ z ∈ lineFinset M N v ((v.1 : ℤ) * z0.2 - v.2 * z0.1), translate S w i z = 0) :
    ∀ i : Fin n, ∀ v ∈ S, ∀ t, lineSum M N v t (fun z => (translate S w i z : ℝ)) = 0 := by
  intro i v hv t
  rw [lineSum_eq]
  by_cases he : ∃ z0 ∈ Finset.range M ×ˢ Finset.range N, (v.1 : ℤ) * z0.2 - v.2 * z0.1 = t
  · obtain ⟨z0, hz0, rfl⟩ := he
    have := hcheck i v hv z0 hz0
    exact_mod_cast this
  · have : lineFinset M N v t = ∅ := by
      ext z
      simp only [lineFinset, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hz ht
      exact he ⟨z, hz, ht⟩
    rw [this, Finset.sum_empty]

end XrayMath.Rounding
