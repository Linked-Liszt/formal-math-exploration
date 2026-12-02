import XrayMath.Ghost.Coordinates
import XrayMath.Ghost8.Statement

namespace XrayMath.Ghost8
open Ghost (Coordinates Point Direction det xray sum_projection_eq)

def divisiblePair (p : Point) : Prop := p.1 % 3 = 0 ∧ p.2 % 3 = 0
instance (p : Point) : Decidable (divisiblePair p) := inferInstanceAs (Decidable (_ ∧ _))

def divisor (p : Point) : ℤ := if divisiblePair p then 3 else 1
def trim (p : Point) : Point := if divisiblePair p then (p.1/3,p.2/3) else p

private theorem trim_spec (p : Point) :
    divisor p * (trim p).1 = p.1 ∧ divisor p * (trim p).2 = p.2 := by
  by_cases h : divisiblePair p
  · have hx := h.1
    have hy := h.2
    simp [divisor,trim,h]; omega
  · simp [divisor,trim,h]

def Coordinates.views (T : Coordinates) (D : EightDirections) : EightDirections :=
  fun i => trim (T.apply (D i))

theorem Coordinates.bins (T : Coordinates) (v : Direction) (p : Point) :
    divisor (T.apply v) * det (trim (T.apply v)) (T.apply p) = T.delta * det v p := by
  rw [← T.area]
  simp only [det, mul_sub, ← mul_assoc, (trim_spec _).1, (trim_spec _).2]

theorem Coordinates.pairwise_area (T : Coordinates) (D : EightDirections) (i j : Fin 8) :
    divisor (T.apply (D i)) * divisor (T.apply (D j)) * det ((Coordinates.views T) D i) ((Coordinates.views T) D j) =
    T.delta * det (D i) (D j) := by
  rw [← T.area]
  unfold Coordinates.views det
  linear_combination
    (divisor (T.apply (D j)) * (trim (T.apply (D j))).2) * (trim_spec (T.apply (D i))).1 +
    (T.apply (D i)).1 * (trim_spec (T.apply (D j))).2 -
    (divisor (T.apply (D j)) * (trim (T.apply (D j))).1) * (trim_spec (T.apply (D i))).2 -
    (T.apply (D i)).2 * (trim_spec (T.apply (D j))).1

theorem Coordinates.nonparallel {T : Coordinates} (hT : T.delta ≠ 0)
    {D : EightDirections} (hd : Nonparallel D) : Nonparallel ((Coordinates.views T) D) := by
  intro i j hij he
  have h := Coordinates.pairwise_area T D i j
  rw [he, mul_zero] at h
  exact (mul_ne_zero hT (hd i j hij)) h.symm

theorem Coordinates.matching {T : Coordinates} (hT : T.delta ≠ 0) {D : EightDirections}
    {F G : Finset Point} (hx : EqualXRays D F G) :
    EqualXRays ((Coordinates.views T) D) (F.image T.apply) (G.image T.apply) := by
  intro i t
  let w (u : ℤ) : ℕ := if T.delta*u = divisor (T.apply (D i))*t then 1 else 0
  have group (S : Finset Point) : xray (S.image T.apply) ((Coordinates.views T) D i) t =
      ∑ p ∈ S, w (det (D i) p) := by
    unfold xray
    have hc := Finset.sum_boole (R := ℕ) (fun p => det ((Coordinates.views T) D i) p = t) (S.image T.apply)
    simp only [Nat.cast_id] at hc
    rw [← hc, Finset.sum_image (fun _ _ _ _ e => T.injective hT e)]
    apply Finset.sum_congr rfl
    intro p _
    have hn : divisor (T.apply (D i)) ≠ 0 := by simp [divisor]; split <;> norm_num
    simp only [w, ← Coordinates.bins T, mul_right_inj' hn, Coordinates.views]
    split_ifs with e <;> simp_all
  exact (group F).trans ((sum_projection_eq (hx i) w).trans (group G).symm)

#print axioms Coordinates.matching
end XrayMath.Ghost8
