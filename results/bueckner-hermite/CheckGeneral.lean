import Mathlib

/-!
# Bueckner's ambiguity problem: general-degree statements

Attempt by claude-opus-5-5 at xhigh effort, 2026-11-29 (run-queue 2026-11-28, "Opus trial 3").
Standalone file; check from `lean/` with
`./capped.sh -m 8G lake env lean ../results/bueckner-hermite/CheckGeneral.lean`.

Contents.
* `ambiguity P`: the ambiguity polynomial `∑_{m ≤ deg P} P⁽ᵐ⁾(z) P*⁽ᵐ⁾(w) / m!` of an arbitrary
  complex polynomial, as a finite sum (`w` is the outer variable), and `magnitude P`, the data
  `A_P(z,w) A_P(-z,-w)` of the algebraic problem of Bonami–Garrigós–Jaming (eq. (14)).
* `SecondColumn n A E B D a b`: the identity `n U V + 2 ā A E V + 2 b̄ B D U = 0`
  (`U = wr A E`, `V = wr B D`; BGJ eq. (20)).
* `topProduct`, `splitEdgeGeneral`, `secondColumn_of_magnitude`: in **every degree** `N = n + 2`,
  equality `magnitude (A B) = magnitude (A D)` (with `E`, `D` the monic reflections of `A`, `B`)
  implies `SecondColumn N A E B D a b`.  Hypotheses: the reflection relations
  `(A B)(-X) = (-1)^N E D`, `(A D)(-X) = (-1)^N E B`, the degrees, and the top three
  coefficients of the four products (`1`, `±(a ± b)`, `c + d ± a b`).  These elementary
  coefficient facts, and the orthogonality relation `ā b + b̄ a = 0` (BGJ (19), the top
  coefficient of the same identity), are proved on paper (PROOF-general.md), not here.
* `orbitGeneral`, `orbitTrivial`: in every degree, if one factor is a single unbalanced root
  orbit `w` (any multiplicity) times a reflection-invariant factor, `SecondColumn` and the
  orthogonality relation force the other factor to equal its reflection: the split is trivial.
  This is the "k = 1" theorem of PROOF-general.md §3.
-/

open Polynomial Complex
open scoped Polynomial ComplexConjugate

namespace BuecknerGeneral

/-- The ambiguity polynomial of `P`, collected in powers of the outer variable `w`. -/
noncomputable def ambiguity (P : ℂ[X]) : (ℂ[X])[X] :=
  ∑ m ∈ Finset.range (P.natDegree + 1),
    C (C ((m.factorial : ℂ)⁻¹) * derivative^[m] P) *
      (derivative^[m] (P.map (starRingEnd ℂ))).map C

/-- The data of the algebraic ambiguity problem: `A_P(z,w) · A_P(-z,-w)`. -/
noncomputable def magnitude (P : ℂ[X]) := ambiguity P * ambiguity (P.comp (-X))

/-- `P' R - P R'`. -/
noncomputable def wr (P R : ℂ[X]) := derivative P * R - P * derivative R

/-- The second-coefficient identity (BGJ eq. (20)) with degree parameter `n`. -/
def SecondColumn (n : ℝ) (A E B D : ℂ[X]) (a b : ℂ) : Prop :=
  C (n : ℂ) * wr A E * wr B D + 2 * C (conj a) * A * E * wr B D
    + 2 * C (conj b) * B * D * wr A E = 0

private lemma scaledDerivative (s : ℂ) (k : ℕ) (F : ℂ[X]) :
    (X - C s) * derivative ((X - C s)^k * F) =
      (X - C s)^k * (C (k : ℂ) * F + (X - C s) * derivative F) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, derivative_mul]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      Nat.cast_succ, map_add, map_natCast, map_one] at *
    linear_combination (X - C s) * ih

/-- The residue of a difference of logarithmic derivatives counts roots with sign. -/
theorem residue (B D : ℂ[X]) (hB : B ≠ 0) (hD : D ≠ 0) (s b : ℂ)
    (h : (X^2 - C (s^2)) * (derivative B * D - B * derivative D) =
      C (-2*b) * B * D) :
    b = ((D.rootMultiplicity s : ℂ) - (B.rootMultiplicity s : ℂ))*s := by
  obtain ⟨F,hF,hf⟩ := B.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hB s
  obtain ⟨G,hG,hg⟩ := D.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hD s
  let L : ℂ[X] := X - C s
  let m := B.rootMultiplicity s
  let k := D.rootMultiplicity s
  have dF := scaledDerivative s m F
  have dG := scaledDerivative s k G
  have e : (L^m * L^k) * ((X+C s) *
      ((C (m : ℂ)*F + L*derivative F)*G - F*(C (k : ℂ)*G + L*derivative G))
      - C (-2*b)*F*G) = 0 := by
    change B = L^m * F at hF
    change D = L^k * G at hG
    rw [hF,hG] at h
    change L * derivative (L^m * F) = L^m * _ at dF
    change L * derivative (L^k * G) = L^k * _ at dG
    rw [map_pow] at h
    linear_combination h - (X+C s)*L^k*G*dF + (X+C s)*L^m*F*dG
  have l0 : L ≠ 0 := X_sub_C_ne_zero s
  have e' := (mul_eq_zero.mp e).resolve_left (mul_ne_zero (pow_ne_zero _ l0) (pow_ne_zero _ l0))
  have ev := congrArg (eval s) e'
  simp [L] at ev
  have f0 : F.eval s ≠ 0 := fun hz => hf (dvd_iff_isRoot.mpr hz)
  have g0 : G.eval s ≠ 0 := fun hz => hg (dvd_iff_isRoot.mpr hz)
  apply (mul_left_inj' (mul_ne_zero f0 g0)).mp
  change b * _ = (((k : ℂ) - (m : ℂ))*s) * _
  linear_combination ev / 2

/-- One unbalanced root orbit (coefficient `a`, multiplicity `1/u`) against an arbitrary
    factor `B` with reflection `D`: the second-coefficient identity forces `b = 0`. -/
theorem singleOrbit (B D : ℂ[X]) (hB : B ≠ 0) (hD : D ≠ 0)
    (a b : ℂ) (ha : a ≠ 0) (u n : ℝ) (hn : 0 < n)
    (orth : conj a * b + conj b * a = 0)
    (h : (C (conj a) * (X^2 - C ((a*u)^2)) - C ((n : ℂ)*a)) *
      (derivative B * D - B * derivative D) = C (2*a*conj b) * B * D) : b = 0 := by
  have ha2 : 0 < normSq a := normSq_pos.mpr ha
  let t := Real.sqrt (u^2+n/normSq a)
  have ht : t^2 = u^2+n/normSq a := Real.sq_sqrt (by positivity)
  have hs : conj a * (a*(t : ℂ))^2 = conj a * (a*u)^2 + n*a := by
    have ht' : (t : ℂ)^2 = (u : ℂ)^2+(n : ℂ)/(normSq a : ℂ) := by exact_mod_cast ht
    have hnorm : conj a * a = (normSq a : ℂ) := by rw [mul_comm, Complex.mul_conj]
    calc
      _ = a*(conj a*a)*(t : ℂ)^2 := by ring
      _ = _ := by rw [hnorm,ht']; field_simp [ne_of_gt ha2]; rw [← hnorm]; ring
  have hr : (X^2 - C ((a*t)^2)) * (derivative B * D - B * derivative D) =
      C (-2*b)*B*D := by
    apply mul_left_cancel₀ (show C (conj a) ≠ 0 by simpa using ha)
    have hc := congrArg (C : ℂ → ℂ[X]) hs
    have ho := congrArg (C : ℂ → ℂ[X]) orth
    simp only [map_mul,map_add,map_zero] at hc ho
    simp only [map_mul,map_neg,map_ofNat] at h ⊢
    linear_combination h - hc*(derivative B*D-B*derivative D) + 2*ho*B*D
  have br := residue B D hB hD (a*t) b hr
  let v : ℝ := ((D.rootMultiplicity (a*t) : ℝ) - B.rootMultiplicity (a*t))*t
  have bv : b = (v : ℂ)*a := by rw [br]; dsimp [v]; push_cast; ring
  rw [bv] at orth
  simp only [map_mul,conj_ofReal] at orth
  have : (v : ℂ)*a*conj a = 0 := by linear_combination orth / 2
  have hv := (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by simpa using ha))).resolve_right ha
  simpa [hv] using bv


private lemma X2_ne (k : ℂ) : (X^2 - C k : ℂ[X]) ≠ 0 := X_pow_sub_C_ne_zero (by norm_num) k

/-- **Single orbit, every degree.**  Let one factor be `(X - w)^(j+1) · Π` with reflection
    `(X + w)^(j+1) · Π` (so its subleading coefficient is `-(j+1) w` when `Π` is
    reflection-invariant), and let `B`, `D` be arbitrary nonzero polynomials.  If the
    second-coefficient identity holds with some `n > 0` and the orthogonality relation (BGJ (19))
    holds, then `b = 0`. -/
theorem orbitGeneral (n : ℝ) (hn : 0 < n) (w : ℂ) (hw : w ≠ 0) (j : ℕ) (Pi B D : ℂ[X])
    (hPi : Pi ≠ 0) (hB : B ≠ 0) (hD : D ≠ 0) (b : ℂ)
    (orth : conj (-(((j:ℂ)+1)*w)) * b + conj b * (-(((j:ℂ)+1)*w)) = 0)
    (h : SecondColumn n ((X - C w)^(j+1)*Pi) ((X + C w)^(j+1)*Pi) B D (-(((j:ℂ)+1)*w)) b) :
    b = 0 := by
  unfold SecondColumn at h
  set a : ℂ := -(((j:ℂ)+1)*w) with ha
  have hj : ((j:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have ha0 : a ≠ 0 := by rw [ha]; exact neg_ne_zero.mpr (mul_ne_zero hj hw)
  have hY : (X^2 - C (w^2) : ℂ[X]) = (X - C w)*(X + C w) := by simp only [map_pow]; ring
  have hU : wr ((X - C w)^(j+1)*Pi) ((X + C w)^(j+1)*Pi) =
      C (-2*a) * Pi^2 * (X^2 - C (w^2))^j := by
    rw [hY, mul_pow, ha]
    simp only [wr, derivative_mul, derivative_pow_succ, derivative_sub, derivative_add,
      derivative_X, derivative_C, map_mul, map_add, map_ofNat, map_one, map_natCast, map_neg]
    ring
  have hAE : ((X - C w)^(j+1)*Pi) * ((X + C w)^(j+1)*Pi) = Pi^2 * (X^2 - C (w^2))^j *
      (X^2 - C (w^2)) := by rw [hY, mul_pow]; ring
  have key : (Pi^2 * (X^2 - C (w^2))^j) * (2 * ((C (conj a) * (X^2 - C ((a*((1/((j:ℝ)+1):ℝ):ℂ))^2))
      - C ((n:ℂ)*a)) * (derivative B * D - B * derivative D) - C (2*a*conj b) * B * D)) = 0 := by
    have hau : (a*((1/((j:ℝ)+1):ℝ):ℂ))^2 = w^2 := by
      rw [ha]; push_cast; field_simp
    rw [hau]
    rw [hU] at h
    simp only [wr, map_mul, map_neg, map_ofNat, map_pow] at h hAE ⊢
    linear_combination h - 2 * C (conj a) * (derivative B * D - B * derivative D) * hAE
  have hk := (mul_eq_zero.mp ((mul_eq_zero.mp key).resolve_left
    (mul_ne_zero (pow_ne_zero _ hPi) (pow_ne_zero _ (X2_ne _))))).resolve_left (by norm_num)
  exact singleOrbit B D hB hD a b ha0 (1/((j:ℝ)+1)) n hn orth (sub_eq_zero.mp hk)

/-- A vanishing bracket `B' D - B D'` with equal leading coefficients forces `B = D`. -/
theorem wrZero (B D : ℂ[X]) (hB : B ≠ 0) (hD : D ≠ 0) (hlc : B.leadingCoeff = D.leadingCoeff)
    (h : derivative B * D - B * derivative D = 0) : B = D := by
  have mult : ∀ s : ℂ, B.rootMultiplicity s = D.rootMultiplicity s := by
    intro s
    obtain ⟨F,hF,hf⟩ := B.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hB s
    obtain ⟨G,hG,hg⟩ := D.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hD s
    set m := B.rootMultiplicity s
    set k := D.rootMultiplicity s
    have dF := scaledDerivative s m F
    have dG := scaledDerivative s k G
    have e : ((X - C s)^m * (X - C s)^k) * ((C (m:ℂ) * F + (X - C s) * derivative F) * G
        - F * (C (k:ℂ) * G + (X - C s) * derivative G)) = 0 := by
      rw [hF, hG] at h
      linear_combination (X - C s) * h - (X - C s)^k * G * dF + (X - C s)^m * F * dG
    have e' := (mul_eq_zero.mp e).resolve_left
      (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero s)) (pow_ne_zero _ (X_sub_C_ne_zero s)))
    have ev := congrArg (eval s) e'
    simp at ev
    have f0 : F.eval s ≠ 0 := fun hz => hf (dvd_iff_isRoot.mpr hz)
    have g0 : G.eval s ≠ 0 := fun hz => hg (dvd_iff_isRoot.mpr hz)
    have : ((m:ℂ) - k) * (F.eval s * G.eval s) = 0 := by linear_combination ev
    have hmk := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (mul_ne_zero f0 g0))
    exact_mod_cast hmk
  have hroots : B.roots = D.roots := by
    ext s; rw [count_roots, count_roots, mult s]
  have eB := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.splits B).natDegree_eq_card_roots.symm
  have eD := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.splits D).natDegree_eq_card_roots.symm
  rw [← eB, ← eD, hroots, hlc]

/-- **k = 1 in every degree.**  With the hypotheses of `orbitGeneral`, if moreover `B` and `D`
    have the same leading coefficient, then `B = D`: a factor consisting of one unbalanced root
    orbit (any multiplicity, any reflection-invariant cofactor) admits only trivial splits. -/
theorem orbitTrivial (n : ℝ) (hn : 0 < n) (w : ℂ) (hw : w ≠ 0) (j : ℕ) (Pi B D : ℂ[X])
    (hPi : Pi ≠ 0) (hB : B ≠ 0) (hD : D ≠ 0) (hlc : B.leadingCoeff = D.leadingCoeff) (b : ℂ)
    (orth : conj (-(((j:ℂ)+1)*w)) * b + conj b * (-(((j:ℂ)+1)*w)) = 0)
    (h : SecondColumn n ((X - C w)^(j+1)*Pi) ((X + C w)^(j+1)*Pi) B D (-(((j:ℂ)+1)*w)) b) :
    B = D := by
  have hb := orbitGeneral n hn w hw j Pi B D hPi hB hD b orth h
  subst hb
  unfold SecondColumn at h
  set a : ℂ := -(((j:ℂ)+1)*w) with ha
  have hj : ((j:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have ha0 : a ≠ 0 := by rw [ha]; exact neg_ne_zero.mpr (mul_ne_zero hj hw)
  have hY : (X^2 - C (w^2) : ℂ[X]) = (X - C w)*(X + C w) := by simp only [map_pow]; ring
  have hU : wr ((X - C w)^(j+1)*Pi) ((X + C w)^(j+1)*Pi) =
      C (-2*a) * Pi^2 * (X^2 - C (w^2))^j := by
    rw [hY, mul_pow, ha]
    simp only [wr, derivative_mul, derivative_pow_succ, derivative_sub, derivative_add,
      derivative_X, derivative_C, map_mul, map_add, map_ofNat, map_one, map_natCast, map_neg]
    ring
  have hAE : ((X - C w)^(j+1)*Pi) * ((X + C w)^(j+1)*Pi) = Pi^2 * (X^2 - C (w^2))^j *
      (X^2 - C (w^2)) := by rw [hY, mul_pow]; ring
  have key : (Pi^2 * (X^2 - C (w^2))^j) * (2 * ((C (conj a) * (X^2 - C (w^2)) - C ((n:ℂ)*a))
      * wr B D)) = 0 := by
    rw [hU] at h
    simp only [map_mul, map_neg, map_ofNat, map_zero, mul_zero, zero_mul, add_zero, map_pow]
      at h hAE ⊢
    linear_combination h - 2 * C (conj a) * wr B D * hAE
  have hk := (mul_eq_zero.mp ((mul_eq_zero.mp key).resolve_left
    (mul_ne_zero (pow_ne_zero _ hPi) (pow_ne_zero _ (X2_ne _))))).resolve_left (by norm_num)
  have hm : (C (conj a) * (X^2 - C (w^2)) - C ((n:ℂ)*a)) ≠ 0 := by
    intro h0
    have := congrArg (fun p : ℂ[X] => p.coeff 2) h0
    simp only [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C] at this
    norm_num at this
    exact ha0 this
  exact wrZero B D hB hD hlc ((mul_eq_zero.mp hk).resolve_left hm)


/-! ## The top columns of the finite-sum ambiguity polynomial, in every degree -/

lemma coeff_ambiguity (P : ℂ[X]) (j : ℕ) :
    (ambiguity P).coeff j = ∑ m ∈ Finset.range (P.natDegree + 1),
      C ((m.factorial : ℂ)⁻¹ * ((j+m).descFactorial m : ℂ) * conj (P.coeff (j+m)))
        * derivative^[m] P := by
  simp only [ambiguity, finsetSum_coeff, coeff_C_mul, Polynomial.coeff_map,
    coeff_iterate_derivative, nsmul_eq_mul]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  simp only [map_mul, map_natCast]
  ring

lemma col_vanish (P : ℂ[X]) (j : ℕ) (hj : P.natDegree < j) : (ambiguity P).coeff j = 0 := by
  rw [coeff_ambiguity]
  refine Finset.sum_eq_zero (fun m _ => ?_)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j + m)]
  simp

lemma col_top (P : ℂ[X]) (n : ℕ) (h : P.natDegree = n) :
    (ambiguity P).coeff n = C (conj (P.coeff n)) * P := by
  rw [coeff_ambiguity, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n + m)]; simp
  · intro h0; simp at h0

lemma col_sub1 (P : ℂ[X]) (n : ℕ) (h : P.natDegree = n + 1) :
    (ambiguity P).coeff n = C (conj (P.coeff n)) * P
      + C (((n:ℂ)+1) * conj (P.coeff (n+1))) * derivative P := by
  rw [coeff_ambiguity, ← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : 2 ≤ P.natDegree + 1))]
  · simp [Finset.sum_range_succ]
  · intro m _ hm2
    simp only [Finset.mem_range, not_lt] at hm2
    rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n + m)]; simp

lemma col_sub2 (P : ℂ[X]) (n : ℕ) (h : P.natDegree = n + 2) :
    (ambiguity P).coeff n = C (conj (P.coeff n)) * P
      + C (((n:ℂ)+1) * conj (P.coeff (n+1))) * derivative P
      + C (((n+2).choose 2 : ℂ) * conj (P.coeff (n+2))) * derivative (derivative P) := by
  have hc : ((2:ℕ).factorial : ℂ)⁻¹ * ((n + 2).descFactorial 2 : ℂ) = ((n+2).choose 2 : ℂ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; field_simp
  rw [coeff_ambiguity, ← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : 3 ≤ P.natDegree + 1))]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hc]
    simp
  · intro m _ hm2
    simp only [Finset.mem_range, not_lt] at hm2
    rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n + m)]; simp

/-- Columns `w^{2N}` and `w^{2N-2}` of a product of two ambiguity polynomials of degree `N`. -/
lemma topProduct (P R : ℂ[X]) (n : ℕ) (hP : P.natDegree = n + 2) (hR : R.natDegree = n + 2) :
    (ambiguity P * ambiguity R).coeff (2*n+4) =
      (ambiguity P).coeff (n+2) * (ambiguity R).coeff (n+2) ∧
    (ambiguity P * ambiguity R).coeff (2*n+2) =
      (ambiguity P).coeff (n+2) * (ambiguity R).coeff n
      + (ambiguity P).coeff (n+1) * (ambiguity R).coeff (n+1)
      + (ambiguity P).coeff n * (ambiguity R).coeff (n+2) := by
  constructor
  · rw [coeff_mul, Finset.sum_eq_single (n+2, n+2)]
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases h1 : n + 2 < x.1
      · rw [col_vanish P x.1 (by omega), zero_mul]
      · have : n + 2 < x.2 := by
          by_contra h2; apply hne; ext <;> simp <;> omega
        rw [col_vanish R x.2 (by omega), mul_zero]
    · intro h0; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by ring)) h0
  · rw [coeff_mul]
    have hsub : ({(n+2, n), (n+1, n+1), (n, n+2)} : Finset (ℕ × ℕ)) ⊆
        Finset.HasAntidiagonal.antidiagonal (2*n+2) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal]; rcases hx with rfl | rfl | rfl <;> simp <;> ring
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      ring
    · intro x hx hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases h1 : n + 2 < x.1
      · rw [col_vanish P x.1 (by omega), zero_mul]
      · have : n + 2 < x.2 := by
          by_contra h2
          have e1 : x.1 = n + 2 ∨ x.1 = n + 1 ∨ x.1 = n := by omega
          rcases e1 with e | e | e
          · exact hnot.1 (Prod.ext e (by simp; omega))
          · exact hnot.2.1 (Prod.ext e (by simp; omega))
          · exact hnot.2.2 (Prod.ext e (by simp; omega))
        rw [col_vanish R x.2 (by omega), mul_zero]

/-- **The reduction in every degree.**  For a split `P = A B`, `Q = A D` (with `E`, `D` the
    monic reflections of `A`, `B`) of degree `N = n + 2`, equality of the products of
    ambiguity polynomials implies the second-coefficient identity with degree parameter `N`.
    The hypotheses on the top three coefficients of the four products are the elementary facts
    `p_{N-1} = a + b`, `p_{N-2} = c + d + a b` etc. (`a, c` and `b, d` the two subleading
    coefficients of `A` and `B`). -/
theorem splitEdgeGeneral (A B E D : ℂ[X]) (n : ℕ) (a b c d : ℂ)
    (dP : (A*B).natDegree = n+2) (dR : (E*D).natDegree = n+2)
    (dQ : (A*D).natDegree = n+2) (dS : (E*B).natDegree = n+2)
    (p2 : (A*B).coeff (n+2) = 1) (r2 : (E*D).coeff (n+2) = 1)
    (q2 : (A*D).coeff (n+2) = 1) (s2 : (E*B).coeff (n+2) = 1)
    (p1 : (A*B).coeff (n+1) = a+b) (r1 : (E*D).coeff (n+1) = -(a+b))
    (q1 : (A*D).coeff (n+1) = a-b) (s1 : (E*B).coeff (n+1) = -(a-b))
    (p0 : (A*B).coeff n = c+d+a*b) (r0 : (E*D).coeff n = c+d+a*b)
    (q0 : (A*D).coeff n = c+d-a*b) (s0 : (E*B).coeff n = c+d-a*b)
    (h : ambiguity (A*B) * ambiguity (E*D) = ambiguity (A*D) * ambiguity (E*B)) :
    SecondColumn ((n:ℝ)+2) A E B D a b := by
  have h' := congrArg (fun p : (ℂ[X])[X] => p.coeff (2*n+2)) h
  simp only [(topProduct _ _ n dP dR).2, (topProduct _ _ n dQ dS).2] at h'
  rw [col_top _ _ dP, col_top _ _ dR, col_top _ _ dQ, col_top _ _ dS,
    col_sub1 _ _ (by omega : (A*B).natDegree = n + 1 + 1),
    col_sub1 _ _ (by omega : (E*D).natDegree = n + 1 + 1),
    col_sub1 _ _ (by omega : (A*D).natDegree = n + 1 + 1),
    col_sub1 _ _ (by omega : (E*B).natDegree = n + 1 + 1),
    col_sub2 _ _ dP, col_sub2 _ _ dR, col_sub2 _ _ dQ, col_sub2 _ _ dS] at h'
  rw [show n + 1 + 1 = n + 2 by ring] at h'
  simp only [p2, r2, q2, s2, p1, r1, q1, s1, p0, r0, q0, s0, map_one, mul_one, map_add,
    map_sub, map_mul, map_neg, map_natCast, map_ofNat, derivative_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat] at h'
  have hch : (((n+2).choose 2 : ℕ) : ℂ[X]) * 2 = ((n:ℂ[X]) + 2) * ((n:ℂ[X]) + 1) := by
    have e' : ((n+2).choose 2) * 2 = (n+2)*(n+1) := by
      rw [Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega]
      apply Nat.div_mul_cancel
      have := Nat.even_mul_succ_self (n+1)
      rw [mul_comm] at this
      exact this.two_dvd
    exact_mod_cast e'
  unfold SecondColumn wr
  push_cast
  simp only [map_add, map_natCast, map_ofNat]
  linear_combination -h' + (derivative A * E - A * derivative E) *
    (derivative B * D - B * derivative D) * hch


lemma ambiguity_neg (P : ℂ[X]) : ambiguity (-P) = ambiguity P := by
  simp only [ambiguity, natDegree_neg, iterate_derivative_neg, Polynomial.map_neg, mul_neg, C_neg]
  exact Finset.sum_congr rfl (fun m _ => by ring)

lemma ambiguity_sign (P : ℂ[X]) (N : ℕ) : ambiguity ((-1)^N * P) = ambiguity P := by
  rcases Nat.even_or_odd N with hN | hN
  · rw [hN.neg_one_pow, one_mul]
  · rw [hN.neg_one_pow, neg_one_mul, ambiguity_neg]

/-- **From the data to the second-coefficient identity, in every degree `N = n + 2`.**
    If `P = A B`, `Q = A D` have reflections `P(-X) = (-1)^N E D` and `Q(-X) = (-1)^N E B`,
    and `magnitude P = magnitude Q`, then `SecondColumn N A E B D a b` holds, given the
    elementary top-coefficient facts of the four products. -/
theorem secondColumn_of_magnitude (A B E D : ℂ[X]) (n : ℕ) (a b c d : ℂ)
    (hP : (A*B).comp (-X) = (-1)^(n+2) * (E*D)) (hQ : (A*D).comp (-X) = (-1)^(n+2) * (E*B))
    (dP : (A*B).natDegree = n+2) (dR : (E*D).natDegree = n+2)
    (dQ : (A*D).natDegree = n+2) (dS : (E*B).natDegree = n+2)
    (p2 : (A*B).coeff (n+2) = 1) (r2 : (E*D).coeff (n+2) = 1)
    (q2 : (A*D).coeff (n+2) = 1) (s2 : (E*B).coeff (n+2) = 1)
    (p1 : (A*B).coeff (n+1) = a+b) (r1 : (E*D).coeff (n+1) = -(a+b))
    (q1 : (A*D).coeff (n+1) = a-b) (s1 : (E*B).coeff (n+1) = -(a-b))
    (p0 : (A*B).coeff n = c+d+a*b) (r0 : (E*D).coeff n = c+d+a*b)
    (q0 : (A*D).coeff n = c+d-a*b) (s0 : (E*B).coeff n = c+d-a*b)
    (h : magnitude (A*B) = magnitude (A*D)) :
    SecondColumn ((n:ℝ)+2) A E B D a b := by
  unfold magnitude at h
  rw [hP, hQ, ambiguity_sign, ambiguity_sign] at h
  exact splitEdgeGeneral A B E D n a b c d dP dR dQ dS p2 r2 q2 s2 p1 r1 q1 s1 p0 r0 q0 s0 h

#print axioms singleOrbit
#print axioms orbitGeneral
#print axioms wrZero
#print axioms orbitTrivial
#print axioms topProduct
#print axioms splitEdgeGeneral
#print axioms secondColumn_of_magnitude

end BuecknerGeneral
