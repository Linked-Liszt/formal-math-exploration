import XrayMath.Ghost.Hankel

namespace XrayMath.Ghost

structure Coordinates where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Coordinates.apply (T : Coordinates) (p : Point) : Point :=
  (T.a*p.1+T.b*p.2,T.c*p.1+T.d*p.2)

def Coordinates.delta (T : Coordinates) := T.a*T.d-T.b*T.c

theorem Coordinates.area (T : Coordinates) (p q : Point) :
    det (T.apply p) (T.apply q) = T.delta * det p q := by
  simp [Coordinates.apply, Coordinates.delta, det]; ring

theorem Coordinates.injective {T : Coordinates} (h : T.delta ≠ 0) : Function.Injective T.apply := by
  intro p q he
  have x := congrArg Prod.fst he
  have y := congrArg Prod.snd he
  simp only [Coordinates.apply] at x y
  have hx : T.delta * (p.1-q.1) = 0 := by unfold Coordinates.delta; linear_combination T.d*x - T.b*y
  have hy : T.delta * (p.2-q.2) = 0 := by unfold Coordinates.delta; linear_combination T.a*y - T.c*x
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left h))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left h))

def bothEven (p : Point) : Prop := p.1 % 2 = 0 ∧ p.2 % 2 = 0
instance (p : Point) : Decidable (bothEven p) := inferInstanceAs (Decidable (_ ∧ _))

def divisor (p : Point) : ℤ := if bothEven p then 2 else 1
def trim (p : Point) : Point := if bothEven p then (p.1/2,p.2/2) else p

private theorem trim_spec (p : Point) :
    divisor p * (trim p).1 = p.1 ∧ divisor p * (trim p).2 = p.2 := by
  by_cases h : bothEven p
  · have hx := h.1
    have hy := h.2
    simp [divisor,trim,h]; omega
  · simp [divisor,trim,h]

def Coordinates.views (T : Coordinates) (D : SevenDirections) : SevenDirections :=
  fun i => trim (T.apply (D i))

theorem Coordinates.bins (T : Coordinates) (v : Direction) (p : Point) :
    divisor (T.apply v) * det (trim (T.apply v)) (T.apply p) = T.delta * det v p := by
  rw [← T.area]
  simp only [det, mul_sub, ← mul_assoc, (trim_spec _).1, (trim_spec _).2]

theorem Coordinates.pairwise_area (T : Coordinates) (D : SevenDirections) (i j : Fin 7) :
    divisor (T.apply (D i)) * divisor (T.apply (D j)) * det (T.views D i) (T.views D j) =
    T.delta * det (D i) (D j) := by
  rw [← T.area]
  unfold Coordinates.views det
  linear_combination
    (divisor (T.apply (D j)) * (trim (T.apply (D j))).2) * (trim_spec (T.apply (D i))).1 +
    (T.apply (D i)).1 * (trim_spec (T.apply (D j))).2 -
    (divisor (T.apply (D j)) * (trim (T.apply (D j))).1) * (trim_spec (T.apply (D i))).2 -
    (T.apply (D i)).2 * (trim_spec (T.apply (D j))).1

theorem Coordinates.nonparallel {T : Coordinates} (hT : T.delta ≠ 0)
    {D : SevenDirections} (hd : Nonparallel D) : Nonparallel (T.views D) := by
  intro i j hij he
  have h := T.pairwise_area D i j
  rw [he, mul_zero] at h
  exact (mul_ne_zero hT (hd i j hij)) h.symm

theorem Coordinates.matching {T : Coordinates} (hT : T.delta ≠ 0) {D : SevenDirections}
    {F G : Finset Point} (hx : EqualXRays D F G) :
    EqualXRays (T.views D) (F.image T.apply) (G.image T.apply) := by
  intro i t
  let w (u : ℤ) : ℕ := if T.delta*u = divisor (T.apply (D i))*t then 1 else 0
  have group (S : Finset Point) : xray (S.image T.apply) (T.views D i) t =
      ∑ p ∈ S, w (det (D i) p) := by
    unfold xray
    have hc := Finset.sum_boole (R := ℕ) (fun p => det (T.views D i) p = t) (S.image T.apply)
    simp only [Nat.cast_id] at hc
    rw [← hc, Finset.sum_image (fun _ _ _ _ e => T.injective hT e)]
    apply Finset.sum_congr rfl
    intro p _
    have hn : divisor (T.apply (D i)) ≠ 0 := by simp [divisor]; split <;> norm_num
    simp only [w, ← T.bins, mul_right_inj' hn, Coordinates.views]
    split_ifs with e <;> simp_all
  exact (group F).trans ((sum_projection_eq (hx i) w).trans (group G).symm)

#print axioms Coordinates.matching
end XrayMath.Ghost
