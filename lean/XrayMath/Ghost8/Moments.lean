import XrayMath.Ghost8.Statement
import XrayMath.Ghost.Integration

namespace XrayMath.Ghost8
open Ghost (Point Direction det pairing moment sum_projection_eq)
open Polynomial
noncomputable section

private def linear (s : ℚ) (p : Point) : ℚ[X] :=
  C ((p.1 : ℚ) + s * p.2) * X + C (p.2 : ℚ)

private def form (F G : Finset Point) (s : ℚ) (k : ℕ) : ℚ[X] :=
  ∑ p ∈ F, linear s p ^ k - ∑ p ∈ G, linear s p ^ k

private theorem form_degree (F G : Finset Point) (s : ℚ) (k : ℕ) :
    (form F G s k).natDegree ≤ k := by
  have bound (S : Finset Point) : (∑ p ∈ S, linear s p ^ k).natDegree ≤ k := by
    apply natDegree_sum_le_of_forall_le
    intro p _
    rw [natDegree_pow]
    exact (Nat.mul_le_mul_left k (natDegree_linear_le (a := (p.1 : ℚ) + s * p.2)
      (b := (p.2 : ℚ)))).trans_eq (Nat.mul_one _)
  exact (natDegree_sub_le ..).trans (max_le (bound F) (bound G))

private theorem shear_exists (D : EightDirections) (hd : Nonparallel D) :
    ∃ s : ℚ, ∀ i, (D i).1 + s * (D i).2 ≠ 0 := by
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
    (Finset.univ.image (fun i => -((D i).1 : ℚ) / (D i).2))
  refine ⟨s, fun i h => ?_⟩
  by_cases hb : ((D i).2 : ℚ) = 0
  · rw [hb, mul_zero, add_zero] at h
    have ha' : (D i).1 = 0 := by exact_mod_cast h
    have hb' : (D i).2 = 0 := by exact_mod_cast hb
    let j : Fin 8 := if i = 0 then 1 else 0
    have hij : i ≠ j := by by_cases hi : i = 0 <;> simp [j, hi]
    exact hd i j hij (by simp [det, ha', hb'])
  · apply hs
    apply Finset.mem_image.mpr
    exact ⟨i, Finset.mem_univ _, ((eq_div_iff hb).mpr (by linarith)).symm⟩

private def root (s : ℚ) (v : Direction) := -(v.2 : ℚ) / (v.1 + s * v.2)

private theorem root_injective {D : EightDirections} (hd : Nonparallel D)
    {s : ℚ} (hs : ∀ i, (D i).1 + s * (D i).2 ≠ 0) :
    Function.Injective (fun i => root s (D i)) := by
  intro i j he
  by_contra hij
  have h := (div_eq_div_iff (hs i) (hs j)).mp he
  apply hd i j hij
  unfold det
  exact_mod_cast (show ((D i).1 : ℚ) * (D j).2 - (D i).2 * (D j).1 = 0 by linarith)

private theorem form_root {D : EightDirections} {F G : Finset Point} (hx : EqualXRays D F G)
    {s : ℚ} (hs : ∀ i, (D i).1 + s * (D i).2 ≠ 0) (k : ℕ) (i : Fin 8) :
    (form F G s k).eval (root s (D i)) = 0 := by
  have h p : (linear s p).eval (root s (D i)) =
      (det (D i) p : ℚ) / ((D i).1 + s * (D i).2) := by
    simp [linear, root, det]
    field_simp [hs i]
    ring
  simp only [form, eval_sub, eval_finsetSum, eval_pow, h, sub_eq_zero]
  exact sum_projection_eq (hx i) (fun t => ((t : ℚ) / ((D i).1 + s * (D i).2)) ^ k)

private theorem chart_low {D : EightDirections} {F G : Finset Point} (hd : Nonparallel D)
    (hx : EqualXRays D F G) {s : ℚ} (hs : ∀ i, (D i).1 + s * (D i).2 ≠ 0)
    {k : ℕ} (hk : k ≤ 7) : form F G s k = 0 := by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (root_injective hd hs) (form_root hx hs k)
  simpa using (form_degree F G s k).trans_lt (by omega : k < 8)

private theorem chart_eight {D : EightDirections} {F G : Finset Point} (hd : Nonparallel D)
    (hx : EqualXRays D F G) {s : ℚ} (hs : ∀ i, (D i).1 + s * (D i).2 ≠ 0) :
    ∃ c : ℚ, form F G s 8 = C c * ∏ i, linear s (D i) := by
  let P := ∏ i, linear s (D i)
  have hdeg : P.natDegree = 8 := by
    have hi (i : Fin 8) : (linear s (D i)).natDegree = 1 := natDegree_linear (hs i)
    rw [show P = _ from rfl, natDegree_prod]
    · simp [hi]
    · intro i _ h
      simpa [h] using hi i
  have hp : P ≠ 0 := fun h => by simp [h] at hdeg
  let M := form F G s 8
  let c := M.coeff 8 / P.leadingCoeff
  refine ⟨c, sub_eq_zero.mp ?_⟩
  let Q := M - C c * P
  have hlead : Q.coeff 8 = 0 := by
    simp only [Q, coeff_sub, coeff_C_mul, ← hdeg, coeff_natDegree]
    dsimp [c]
    rw [hdeg]
    field_simp [leadingCoeff_ne_zero.mpr hp]
    ring
  have hbound : Q.natDegree ≤ 8 := (natDegree_sub_le ..).trans
    (max_le (form_degree ..) ((natDegree_C_mul_le ..).trans hdeg.le))
  have hlt : Q.natDegree < 8 := by
    by_contra! he
    have heq := le_antisymm hbound he
    rw [← heq, coeff_natDegree, leadingCoeff_eq_zero] at hlead
    simp [hlead] at heq
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q (root_injective hd hs) _ (by simpa using hlt)
  intro i
  have hl : (linear s (D i)).eval (root s (D i)) = 0 := by
    simp [linear, root]
    field_simp [hs i]
    ring
  have hev : P.eval (root s (D i)) = 0 := by
    rw [show P = _ from rfl, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hl
  simp [Q, M, form_root hx hs, hev]


variable {A : Type*} [CommRing A] [Algebra ℚ A]

private def undo (s : ℚ) (U V : A) :=
  MvPolynomial.aeval (R := ℚ) ![U, V - algebraMap ℚ A s * U]

private theorem undo_linear (s : ℚ) (U V : A) (p : Point) :
    undo s U V ((linear s p).homogenize 1) = pairing p U V := by
  simp only [linear, homogenize_add, homogenize_C_mul, homogenize_X (by decide : 1 ≠ 0),
    homogenize_C, Nat.sub_self, pow_zero, mul_one, pow_one]
  simp [undo, pairing]
  ring

private theorem homogenize_power (p : ℚ[X]) (hp : p.natDegree ≤ 1) (k : ℕ) :
    (p ^ k).homogenize k = p.homogenize 1 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, homogenize_mul, ih, pow_succ]
    · rw [natDegree_pow]
      simpa using Nat.mul_le_mul_left k hp
    · exact hp

private theorem undo_form (F G : Finset Point) (s : ℚ) (k : ℕ) (U V : A) :
    undo s U V ((form F G s k).homogenize k) = moment F G k U V := by
  simp only [form, moment, homogenize_sub, homogenize_finsetSum, map_sub, map_sum]
  have hp (p : Point) := homogenize_power (linear s p) (show _ ≤ 1 from natDegree_linear_le) k
  simp only [hp, map_pow, undo_linear]

theorem moment_low {D : EightDirections} {F G : Finset Point} (hd : Nonparallel D)
    (hx : EqualXRays D F G) {k : ℕ} (hk : k ≤ 7) (U V : A) :
    moment F G k U V = 0 := by
  obtain ⟨s, hs⟩ := shear_exists D hd
  rw [← undo_form F G s, chart_low hd hx hs hk, homogenize_zero, map_zero]

theorem moment_eight {D : EightDirections} {F G : Finset Point} (hd : Nonparallel D)
    (hx : EqualXRays D F G) :
    ∃ c : ℚ, ∀ U V : A, moment F G 8 U V = algebraMap ℚ A c * ∏ i, pairing (D i) U V := by
  obtain ⟨s, hs⟩ := shear_exists D hd
  obtain ⟨c, hc⟩ := chart_eight hd hx hs
  refine ⟨c, fun U V => ?_⟩
  rw [← undo_form F G s, hc, homogenize_C_mul, map_mul]
  have h := homogenize_finsetProd (s := (Finset.univ : Finset (Fin 8)))
    (p := fun i => linear s (D i)) (n := fun _ => 1) (fun _ _ => natDegree_linear_le)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  norm_num at h
  rw [h, map_prod]
  simp only [undo_linear]
  rw [show undo s U V (MvPolynomial.C c) = algebraMap ℚ A c by simp [undo]]

theorem matches_seven {D : EightDirections} {F G : Finset Point} (hd : Nonparallel D)
    (hx : EqualXRays D F G) : Ghost.MatchesThrough F G 7 :=
  Ghost.matches_of_forms fun _ hk => moment_low hd hx hk _ _

#print axioms matches_seven
#print axioms moment_low
#print axioms moment_eight
end
end XrayMath.Ghost8
