import XrayMath.Floodlights.Statement

/-!
# Chains of five wedges cover a convex pentagon

Lean versions of `results/five-floodlights/PROOF-f1.md`, section 3: Lemma 3.2 (`no_gap`),
Proposition 3.3 (`uncovered_cases`), Lemmas 3.4-3.6 (`no_allA_of_rule`, `no_allB_of_rule`,
`no_three_left`, `no_three_right`) and the covering part of Theorem 3.7 (`chain_cover`).
The lemmas `hull_nonneg` ... `comb_nonneg` are taken over from the earlier run
(`results/five-floodlights/Check.lean`).
-/

open Real Set

namespace XrayMath.Floodlights

theorem hull_nonneg {V : Fin 5 → ℝ × ℝ} {u w x : ℝ × ℝ}
    (hV : ∀ k, 0 ≤ cross (w - u) (V k - u)) (hx : x ∈ convexHull ℝ (range V)) :
    0 ≤ cross (w - u) (x - u) := by
  have hconv : Convex ℝ {y : ℝ × ℝ | 0 ≤ cross (w - u) (y - u)} := by
    intro y hy z hz a b ha hb hab
    simp only [mem_ofPred_eq, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hy hz ⊢
    have e : (w.1 - u.1) * (a * y.2 + b * z.2 - u.2) - (w.2 - u.2) * (a * y.1 + b * z.1 - u.1)
        = a * ((w.1 - u.1) * (y.2 - u.2) - (w.2 - u.2) * (y.1 - u.1))
          + b * ((w.1 - u.1) * (z.2 - u.2) - (w.2 - u.2) * (z.1 - u.1)) := by
      have h2 : u.2 = (a + b) * u.2 := by rw [hab]; ring
      have h1 : u.1 = (a + b) * u.1 := by rw [hab]; ring
      nth_rewrite 1 [h2]; nth_rewrite 2 [h1]; ring
    rw [e]; positivity
  exact convexHull_min (by rintro _ ⟨k, rfl⟩; exact hV k) hconv hx

/-- Points of the hull lie weakly left of every directed edge `V i → V (i+1)`. -/
theorem edge_nonneg {V : Fin 5 → ℝ × ℝ} (hV : ConvexPentagon V) {x : ℝ × ℝ}
    (hx : x ∈ convexHull ℝ (range V)) (i : Fin 5) :
    0 ≤ cross (V (i + 1) - V i) (x - V i) := by
  apply hull_nonneg _ hx
  intro k
  by_cases hk : k = i
  · subst hk; simp [cross]
  by_cases hk1 : k = i + 1
  · subst hk1; simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring_nf; rfl
  exact (hV i (i + 1) k (by fin_cases i <;> decide) (by
    fin_cases i <;> fin_cases k <;> simp_all <;> decide)).le

/-! ### The three disjointness facts, in coordinates -/

/-- Fact 1. `q` lies on the segment `[a, b]` of a directed edge, `x` is weakly left of that edge,
`Vi`, `Vi1` are strictly left of it and `(q, Vi, Vi1)` is positively oriented. Then `x` cannot be
strictly left of `Vi → q` and strictly right of `Vi1 → q` at the same time. -/
theorem fact1 {Vi Vi1 a b x : ℝ × ℝ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hEx : 0 ≤ cross (b - a) (x - a))
    (hA : 0 < cross (b - a) (Vi - a)) (hB : 0 < cross (b - a) (Vi1 - a))
    (hT1 : 0 < cross (Vi - a) (Vi1 - a)) (hT2 : 0 < cross (Vi - b) (Vi1 - b))
    (h1 : cross (x - Vi) ((1 - s) • a + s • b - Vi) < 0)
    (h2 : cross ((1 - s) • a + s • b - Vi1) (x - Vi1) < 0) : False := by
  set q : ℝ × ℝ := (1 - s) • a + s • b with hq
  -- the relevant cross products, re-expressed
  have eAB : cross (Vi - q) (Vi1 - q) = (1 - s) * cross (Vi - a) (Vi1 - a)
      + s * cross (Vi - b) (Vi1 - b) := by
    simp only [hq, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]; ring
  have eA : cross (b - a) (Vi - q) = cross (b - a) (Vi - a) := by
    simp only [hq, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]; ring
  have eB : cross (b - a) (Vi1 - q) = cross (b - a) (Vi1 - a) := by
    simp only [hq, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]; ring
  have eX : cross (b - a) (x - q) = cross (b - a) (x - a) := by
    simp only [hq, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]; ring
  have eAX : cross (Vi - q) (x - q) = cross (x - Vi) (q - Vi) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  have eBX : cross (x - q) (Vi1 - q) = cross (q - Vi1) (x - Vi1) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  have iden : cross (Vi - q) (Vi1 - q) * cross (b - a) (x - q)
      = cross (x - q) (Vi1 - q) * cross (b - a) (Vi - q)
        + cross (Vi - q) (x - q) * cross (b - a) (Vi1 - q) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  rw [eAB, eA, eB, eX, eAX, eBX] at iden
  have hpos : 0 < (1 - s) * cross (Vi - a) (Vi1 - a) + s * cross (Vi - b) (Vi1 - b) := by
    rcases eq_or_lt_of_le hs0 with h | h
    · subst h; simpa using hT1
    · nlinarith
  have lhs : 0 ≤ ((1 - s) * cross (Vi - a) (Vi1 - a) + s * cross (Vi - b) (Vi1 - b))
      * cross (b - a) (x - a) := mul_nonneg hpos.le hEx
  have r1 : cross (q - Vi1) (x - Vi1) * cross (b - a) (Vi - a) < 0 := mul_neg_of_neg_of_pos h2 hA
  have r2 : cross (x - Vi) (q - Vi) * cross (b - a) (Vi1 - a) < 0 := mul_neg_of_neg_of_pos h1 hB
  linarith

/-- Affine barycentric identity for a triangle `a b c` and an affine function
`L y = α * y.1 + β * y.2 + γ`. -/
theorem bary (a b c x : ℝ × ℝ) (α β γ : ℝ) :
    cross (b - a) (c - a) * (α * x.1 + β * x.2 + γ)
      = cross (c - b) (x - b) * (α * a.1 + β * a.2 + γ)
        + cross (a - c) (x - c) * (α * b.1 + β * b.2 + γ)
        + cross (b - a) (x - a) * (α * c.1 + β * c.2 + γ) := by
  simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring

/-- Fact 2. `q = (1-s) Vj + s Vjm1` lies on the edge `[Vjm1, Vj]`; `x` is weakly left of the edges
`Vjm2 → Vjm1` and `Vjm1 → Vj`; `P2` is such that `Vjm2` is weakly and `Vjm1` strictly left of
`Vj → P2`. Then `x` cannot be strictly right of both `Vjm2 → q` and `Vj → P2`. -/
theorem fact2 {Vjm2 Vjm1 Vj P2 x : ℝ × ℝ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hE1 : 0 ≤ cross (Vjm1 - Vjm2) (x - Vjm2)) (hE2 : 0 ≤ cross (Vj - Vjm1) (x - Vjm1))
    (hD : 0 < cross (Vjm1 - Vjm2) (Vj - Vjm2))
    (hL1 : 0 ≤ cross (P2 - Vj) (Vjm2 - Vj)) (hL2 : 0 < cross (P2 - Vj) (Vjm1 - Vj))
    (hA1 : cross ((1 - s) • Vj + s • Vjm1 - Vjm2) (x - Vjm2) < 0)
    (hA2 : cross (P2 - Vj) (x - Vj) < 0) : False := by
  set q : ℝ × ℝ := (1 - s) • Vj + s • Vjm1 with hq
  -- L y = cross (P2 - Vj) (y - Vj), written as an affine function
  set α := -(P2.2 - Vj.2); set β := P2.1 - Vj.1
  set γ := -(α * Vj.1 + β * Vj.2)
  have hL : ∀ y : ℝ × ℝ, α * y.1 + β * y.2 + γ = cross (P2 - Vj) (y - Vj) := by
    intro y; simp only [α, β, γ, cross, Prod.fst_sub, Prod.snd_sub]; ring
  have B := bary Vjm2 Vjm1 q x α β γ
  simp only [hL] at B
  have eD : cross (Vjm1 - Vjm2) (q - Vjm2) = (1 - s) * cross (Vjm1 - Vjm2) (Vj - Vjm2) := by
    simp only [hq, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]; ring
  have ef2 : cross (q - Vjm1) (x - Vjm1) = (1 - s) * cross (Vj - Vjm1) (x - Vjm1) := by
    simp only [hq, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]; ring
  have ef3 : cross (Vjm2 - q) (x - q) = -cross (q - Vjm2) (x - Vjm2) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  have eLq : cross (P2 - Vj) (q - Vj) = s * cross (P2 - Vj) (Vjm1 - Vj) := by
    simp only [hq, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]; ring
  rw [eD, ef2, ef3, eLq] at B
  have t1 : 0 ≤ (1 - s) * cross (Vj - Vjm1) (x - Vjm1) * cross (P2 - Vj) (Vjm2 - Vj) :=
    mul_nonneg (mul_nonneg (by linarith) hE2) hL1
  have t2 : 0 < -cross (q - Vjm2) (x - Vjm2) * cross (P2 - Vj) (Vjm1 - Vj) :=
    mul_pos (by linarith) hL2
  have t3 : 0 ≤ cross (Vjm1 - Vjm2) (x - Vjm2) * (s * cross (P2 - Vj) (Vjm1 - Vj)) :=
    mul_nonneg hE1 (mul_nonneg hs0 hL2.le)
  have t4 : (1 - s) * cross (Vjm1 - Vjm2) (Vj - Vjm2) * cross (P2 - Vj) (x - Vj) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hD.le) hA2.le
  linarith

/-- Fact 3. `q = (1-s) Vk + s Vk1` lies on the edge `[Vk, Vk1]`; `x` is weakly left of the edges
`Vk → Vk1` and `Vk1 → Vk2`; `Vk1` is strictly and `Vk2` weakly right of `Vk → P3`. Then `x` cannot
be strictly left of both `Vk2 → q` and `Vk → P3`. -/
theorem fact3 {Vk Vk1 Vk2 P3 x : ℝ × ℝ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hE1 : 0 ≤ cross (Vk1 - Vk) (x - Vk)) (hE2 : 0 ≤ cross (Vk2 - Vk1) (x - Vk1))
    (hD : 0 < cross (Vk1 - Vk) (Vk2 - Vk))
    (hM1 : 0 < cross (Vk1 - Vk) (P3 - Vk)) (hM2 : 0 ≤ cross (Vk2 - Vk) (P3 - Vk))
    (hB2 : cross (x - Vk2) ((1 - s) • Vk + s • Vk1 - Vk2) < 0)
    (hB0 : cross (x - Vk) (P3 - Vk) < 0) : False := by
  set q : ℝ × ℝ := (1 - s) • Vk + s • Vk1 with hq
  -- L y = cross (y - Vk) (P3 - Vk)
  set α := P3.2 - Vk.2; set β := -(P3.1 - Vk.1)
  set γ := -(α * Vk.1 + β * Vk.2)
  have hL : ∀ y : ℝ × ℝ, α * y.1 + β * y.2 + γ = cross (y - Vk) (P3 - Vk) := by
    intro y; simp only [α, β, γ, cross, Prod.fst_sub, Prod.snd_sub]; ring
  have B := bary q Vk1 Vk2 x α β γ
  simp only [hL] at B
  have eD : cross (Vk1 - q) (Vk2 - q) = (1 - s) * cross (Vk1 - Vk) (Vk2 - Vk) := by
    simp only [hq, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]; ring
  have ef1 : cross (q - Vk2) (x - Vk2) = -cross (x - Vk2) (q - Vk2) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  have ef3 : cross (Vk1 - q) (x - q) = (1 - s) * cross (Vk1 - Vk) (x - Vk) := by
    simp only [hq, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]; ring
  have eLq : cross (q - Vk) (P3 - Vk) = s * cross (Vk1 - Vk) (P3 - Vk) := by
    simp only [hq, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]; ring
  rw [eD, ef1, ef3, eLq] at B
  have t1 : 0 ≤ cross (Vk2 - Vk1) (x - Vk1) * (s * cross (Vk1 - Vk) (P3 - Vk)) :=
    mul_nonneg hE2 (mul_nonneg hs0 hM1.le)
  have t2 : 0 < -cross (x - Vk2) (q - Vk2) * cross (Vk1 - Vk) (P3 - Vk) :=
    mul_pos (by linarith) hM1
  have t3 : 0 ≤ (1 - s) * cross (Vk1 - Vk) (x - Vk) * cross (Vk2 - Vk) (P3 - Vk) :=
    mul_nonneg (mul_nonneg (by linarith) hE1) hM2
  have t4 : (1 - s) * cross (Vk1 - Vk) (Vk2 - Vk) * cross (x - Vk) (P3 - Vk) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hD.le) hB0.le
  linarith

/-! ### Helpers -/

theorem cross_self (a : ℝ × ℝ) : cross a a = 0 := by simp only [cross]; ring

theorem seg_param {x y z : ℝ × ℝ} (h : z ∈ segment ℝ x y) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ z = (1 - s) • x + s • y := by
  rw [segment_eq_image] at h
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := h
  exact ⟨s, hs0, hs1, rfl⟩

theorem seg_param' {x y z : ℝ × ℝ} (h : z ∈ segment ℝ x y) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ z = (1 - s) • y + s • x := by
  obtain ⟨s, hs0, hs1, rfl⟩ := seg_param h
  refine ⟨1 - s, by linarith, by linarith, ?_⟩
  simp only [sub_sub_cancel]; abel

theorem cross_comb_left (a b u w : ℝ × ℝ) (s : ℝ) :
    cross ((1 - s) • a + s • b - u) w = (1 - s) * cross (a - u) w + s * cross (b - u) w := by
  simp only [cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]; ring

theorem cross_comb_right (a b u w : ℝ × ℝ) (s : ℝ) :
    cross w ((1 - s) • a + s • b - u) = (1 - s) * cross w (a - u) + s * cross w (b - u) := by
  simp only [cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]; ring

theorem comb_pos {s X Y : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hX : 0 < X) (hY : 0 < Y) :
    0 < (1 - s) * X + s * Y := by
  rcases eq_or_lt_of_le hs0 with h | h
  · subst h; simpa using hX
  · nlinarith

theorem comb_nonneg {s X Y : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ (1 - s) * X + s * Y := by
  have : 0 ≤ 1 - s := by linarith
  positivity


/-! ### Junctions on the far path -/

theorem cross_sub_self_left (a w : ℝ × ℝ) : cross (a - a) w = 0 := by
  simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring

theorem cross_sub_self_right (a w : ℝ × ℝ) : cross w (a - a) = 0 := by
  simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring

theorem cross_flip (x a b : ℝ × ℝ) : cross (x - a) (b - a) = cross (a - b) (x - b) := by
  simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring

/-- `q` lies on one of the four edges that are not opposite to `V j`. -/
def OnFarPath (V : Fin 5 → ℝ × ℝ) (j : Fin 5) (q : ℝ × ℝ) : Prop :=
  q ∈ segment ℝ (V (j - 2)) (V (j - 1)) ∨ q ∈ segment ℝ (V (j - 1)) (V j) ∨
    q ∈ segment ℝ (V j) (V (j + 1)) ∨ q ∈ segment ℝ (V (j + 1)) (V (j + 2))

/-- Lemma 3.2: adjacent wedges leave no gap. -/
theorem no_gap {V p : Fin 5 → ℝ × ℝ} (hV : ConvexPentagon V) (hp : ∀ j, OnFarPath V j (p j))
    {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ (range V)) (i : Fin 5)
    (h1 : cross (x - V i) (p (i + 3) - V i) < 0) :
    ¬ cross (p (i + 1 + 2) - V (i + 1)) (x - V (i + 1)) < 0 := by
  intro h2
  have hE := edge_nonneg hV hx
  have e12 : (i + 1 + 2 : Fin 5) = i + 3 := by fin_cases i <;> decide
  rw [e12] at h2
  have ea : (i + 3 - 2 : Fin 5) = i + 1 := by fin_cases i <;> decide
  have eb : (i + 3 - 1 : Fin 5) = i + 2 := by fin_cases i <;> decide
  have ec : (i + 3 + 1 : Fin 5) = i + 4 := by fin_cases i <;> decide
  have ed : (i + 3 + 2 : Fin 5) = i := by fin_cases i <;> decide
  have hq := hp (i + 3)
  unfold OnFarPath at hq
  rw [ea, eb, ec, ed] at hq
  rcases hq with h | h | h | h
  · -- q on the edge V (i+1) V (i+2): the chord from V (i+1) runs along that edge
    obtain ⟨s, hs0, hs1, hq⟩ := seg_param h
    rw [hq, cross_comb_left, cross_sub_self_left] at h2
    have hEx := hE (i + 1)
    have e : (i + 1 + 1 : Fin 5) = i + 2 := by fin_cases i <;> decide
    rw [e] at hEx
    nlinarith
  · obtain ⟨s, hs0, hs1, hq⟩ := seg_param h
    rw [hq] at h1 h2
    have hEx := hE (i + 2)
    have e4 : (i + 2 + 1 : Fin 5) = i + 3 := by fin_cases i <;> decide
    rw [e4] at hEx
    exact fact1 hs0 hs1 hEx
      (hV (i + 2) (i + 3) i (by fin_cases i <;> decide) (by fin_cases i <;> decide))
      (hV (i + 2) (i + 3) (i + 1) (by fin_cases i <;> decide) (by fin_cases i <;> decide))
      (hV (i + 2) i (i + 1) (by fin_cases i <;> decide) (by fin_cases i <;> decide))
      (hV (i + 3) i (i + 1) (by fin_cases i <;> decide) (by fin_cases i <;> decide)) h1 h2
  · obtain ⟨s, hs0, hs1, hq⟩ := seg_param h
    rw [hq] at h1 h2
    have hEx := hE (i + 3)
    rw [ec] at hEx
    exact fact1 hs0 hs1 hEx
      (hV (i + 3) (i + 4) i (by fin_cases i <;> decide) (by fin_cases i <;> decide))
      (hV (i + 3) (i + 4) (i + 1) (by fin_cases i <;> decide) (by fin_cases i <;> decide))
      (hV (i + 3) i (i + 1) (by fin_cases i <;> decide) (by fin_cases i <;> decide))
      (hV (i + 4) i (i + 1) (by fin_cases i <;> decide) (by fin_cases i <;> decide)) h1 h2
  · -- q on the edge V (i+4) V i: the chord from V i runs along that edge
    obtain ⟨s, hs0, hs1, hq⟩ := seg_param h
    rw [hq, cross_comb_right, cross_sub_self_right, cross_flip] at h1
    have hEx := hE (i + 4)
    have e : (i + 4 + 1 : Fin 5) = i := by fin_cases i <;> decide
    rw [e] at hEx
    nlinarith

/-- Proposition 3.3: a point of the pentagon outside all five wedges is strictly to the right of
all five chords `V i → p (i+2)`, or strictly to the left of all five chords `V i → p (i+3)`. -/
theorem uncovered_cases {V p : Fin 5 → ℝ × ℝ} (hV : ConvexPentagon V)
    (hp : ∀ j, OnFarPath V j (p j)) {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ (range V))
    (hnot : ∀ i, x ∉ wedge (V i) (p (i + 2)) (p (i + 3))) :
    (∀ i, cross (p (i + 2) - V i) (x - V i) < 0) ∨ (∀ i, cross (x - V i) (p (i + 3) - V i) < 0) := by
  have hAB : ∀ i, cross (p (i + 2) - V i) (x - V i) < 0 ∨ cross (x - V i) (p (i + 3) - V i) < 0 := by
    intro i
    have h := hnot i
    simp only [wedge, mem_ofPred_eq, not_and_or, not_le] at h
    exact h
  by_cases hB : ∃ i, cross (x - V i) (p (i + 3) - V i) < 0
  · right
    obtain ⟨i, hi⟩ := hB
    have step : ∀ m : Fin 5, cross (x - V m) (p (m + 3) - V m) < 0 →
        cross (x - V (m + 1)) (p (m + 1 + 3) - V (m + 1)) < 0 := by
      intro m hm
      rcases hAB (m + 1) with h | h
      · exact absurd h (no_gap hV hp hx m hm)
      · exact h
    have h1 := step i hi
    have h2 := step _ h1
    have h3 := step _ h2
    have h4 := step _ h3
    intro m
    have : m = i ∨ m = i + 1 ∨ m = i + 1 + 1 ∨ m = i + 1 + 1 + 1 ∨ m = i + 1 + 1 + 1 + 1 := by
      fin_cases i <;> fin_cases m <;> decide
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact hi
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · left
    push Not at hB
    intro m
    rcases hAB m with h | h
    · exact h
    · exact absurd h (not_lt.mpr (hB m))

/-- Rule A (Lemma 3.4), geometric form. -/
def RuleA (V p : Fin 5 → ℝ × ℝ) : Prop :=
  ∃ j : Fin 5, (p j ∈ segment ℝ (V (j - 2)) (V (j - 1)) ∨ p j ∈ segment ℝ (V (j - 1)) (V j)) ∧
    (p (j + 2) ∈ segment ℝ (V j) (V (j + 1)) ∨ p (j + 2) ∈ segment ℝ (V (j + 1)) (V (j + 2)) ∨
      p (j + 2) ∈ segment ℝ (V (j + 2)) (V (j + 3)))

/-- Rule B (Lemma 3.5), geometric form. -/
def RuleB (V p : Fin 5 → ℝ × ℝ) : Prop :=
  ∃ k : Fin 5, (p k ∈ segment ℝ (V k) (V (k + 1)) ∨ p k ∈ segment ℝ (V (k + 1)) (V (k + 2))) ∧
    (p (k + 3) ∈ segment ℝ (V (k + 2)) (V (k + 3)) ∨ p (k + 3) ∈ segment ℝ (V (k + 3)) (V (k + 4)) ∨
      p (k + 3) ∈ segment ℝ (V (k + 4)) (V k))

/-- Lemma 3.4: under rule A no point of the pentagon is strictly right of all chords
`V i → p (i+2)`. -/
theorem no_allA_of_rule {V p : Fin 5 → ℝ × ℝ} (hV : ConvexPentagon V) (hr : RuleA V p)
    {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ (range V))
    (hall : ∀ i, cross (p (i + 2) - V i) (x - V i) < 0) : False := by
  have hE := edge_nonneg hV hx
  obtain ⟨j, hj, hj2⟩ := hr
  rcases hj with h | h
  · -- p j on the edge V (j-2) V (j-1): the chord from V (j-2) runs along that edge
    obtain ⟨s, hs0, hs1, hq⟩ := seg_param h
    have hA := hall (j - 2)
    have e : (j - 2 + 2 : Fin 5) = j := by fin_cases j <;> decide
    rw [e, hq, cross_comb_left, cross_sub_self_left] at hA
    have hEx := hE (j - 2)
    have e1 : (j - 2 + 1 : Fin 5) = j - 1 := by fin_cases j <;> decide
    rw [e1] at hEx
    nlinarith
  · obtain ⟨s, hs0, hs1, hq⟩ := seg_param' h
    have hA1 := hall (j - 2)
    have e22 : (j - 2 + 2 : Fin 5) = j := by fin_cases j <;> decide
    rw [e22, hq] at hA1
    have hA2 := hall j
    have hE1 := hE (j - 2)
    have e21 : (j - 2 + 1 : Fin 5) = j - 1 := by fin_cases j <;> decide
    rw [e21] at hE1
    have hE2 := hE (j - 1)
    have e11 : (j - 1 + 1 : Fin 5) = j := by fin_cases j <;> decide
    rw [e11] at hE2
    have em2 : (j - 2 : Fin 5) = j + 3 := by fin_cases j <;> decide
    have em1 : (j - 1 : Fin 5) = j + 4 := by fin_cases j <;> decide
    rcases hj2 with g | g | g
    · -- p (j+2) on the edge V j V (j+1): the chord from V j runs along that edge
      obtain ⟨t, ht0, ht1, hq2⟩ := seg_param g
      rw [hq2, cross_comb_left, cross_sub_self_left] at hA2
      have hEx := hE j
      nlinarith
    · obtain ⟨t, ht0, ht1, hq2⟩ := seg_param g
      have hL1 : 0 ≤ cross (p (j + 2) - V j) (V (j - 2) - V j) := by
        rw [em2, hq2, cross_comb_left]
        exact comb_nonneg ht0 ht1
          (hV j (j + 1) (j + 3) (by fin_cases j <;> decide) (by fin_cases j <;> decide)).le
          (hV j (j + 2) (j + 3) (by fin_cases j <;> decide) (by fin_cases j <;> decide)).le
      have hL2 : 0 < cross (p (j + 2) - V j) (V (j - 1) - V j) := by
        rw [em1, hq2, cross_comb_left]
        exact comb_pos ht0 ht1
          (hV j (j + 1) (j + 4) (by fin_cases j <;> decide) (by fin_cases j <;> decide))
          (hV j (j + 2) (j + 4) (by fin_cases j <;> decide) (by fin_cases j <;> decide))
      exact fact2 hs0 hs1 hE1 hE2
        (hV (j - 2) (j - 1) j (by fin_cases j <;> decide) (by fin_cases j <;> decide))
        hL1 hL2 hA1 hA2
    · obtain ⟨t, ht0, ht1, hq2⟩ := seg_param g
      have hL1 : 0 ≤ cross (p (j + 2) - V j) (V (j - 2) - V j) := by
        rw [em2, hq2, cross_comb_left]
        exact comb_nonneg ht0 ht1
          (hV j (j + 2) (j + 3) (by fin_cases j <;> decide) (by fin_cases j <;> decide)).le
          (cross_self _).symm.le
      have hL2 : 0 < cross (p (j + 2) - V j) (V (j - 1) - V j) := by
        rw [em1, hq2, cross_comb_left]
        exact comb_pos ht0 ht1
          (hV j (j + 2) (j + 4) (by fin_cases j <;> decide) (by fin_cases j <;> decide))
          (hV j (j + 3) (j + 4) (by fin_cases j <;> decide) (by fin_cases j <;> decide))
      exact fact2 hs0 hs1 hE1 hE2
        (hV (j - 2) (j - 1) j (by fin_cases j <;> decide) (by fin_cases j <;> decide))
        hL1 hL2 hA1 hA2

/-- Lemma 3.5: under rule B no point of the pentagon is strictly left of all chords
`V i → p (i+3)`. -/
theorem no_allB_of_rule {V p : Fin 5 → ℝ × ℝ} (hV : ConvexPentagon V) (hr : RuleB V p)
    {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ (range V))
    (hall : ∀ i, cross (x - V i) (p (i + 3) - V i) < 0) : False := by
  have hE := edge_nonneg hV hx
  obtain ⟨k, hk, hk3⟩ := hr
  have e5 : (k + 2 + 3 : Fin 5) = k := by fin_cases k <;> decide
  rcases hk with h | h
  · obtain ⟨s, hs0, hs1, hq⟩ := seg_param h
    have hBk := hall k
    have hBk2 := hall (k + 2)
    rw [e5, hq] at hBk2
    have hE2 := hE (k + 1)
    have e11 : (k + 1 + 1 : Fin 5) = k + 2 := by fin_cases k <;> decide
    rw [e11] at hE2
    rcases hk3 with g | g | g
    · obtain ⟨t, ht0, ht1, hq3⟩ := seg_param g
      have hM1 : 0 < cross (V (k + 1) - V k) (p (k + 3) - V k) := by
        rw [hq3, cross_comb_right]
        exact comb_pos ht0 ht1
          (hV k (k + 1) (k + 2) (by fin_cases k <;> decide) (by fin_cases k <;> decide))
          (hV k (k + 1) (k + 3) (by fin_cases k <;> decide) (by fin_cases k <;> decide))
      have hM2 : 0 ≤ cross (V (k + 2) - V k) (p (k + 3) - V k) := by
        rw [hq3, cross_comb_right]
        exact comb_nonneg ht0 ht1 (cross_self _).symm.le
          (hV k (k + 2) (k + 3) (by fin_cases k <;> decide) (by fin_cases k <;> decide)).le
      exact fact3 hs0 hs1 (hE k) hE2
        (hV k (k + 1) (k + 2) (by fin_cases k <;> decide) (by fin_cases k <;> decide))
        hM1 hM2 hBk2 hBk
    · obtain ⟨t, ht0, ht1, hq3⟩ := seg_param g
      have hM1 : 0 < cross (V (k + 1) - V k) (p (k + 3) - V k) := by
        rw [hq3, cross_comb_right]
        exact comb_pos ht0 ht1
          (hV k (k + 1) (k + 3) (by fin_cases k <;> decide) (by fin_cases k <;> decide))
          (hV k (k + 1) (k + 4) (by fin_cases k <;> decide) (by fin_cases k <;> decide))
      have hM2 : 0 ≤ cross (V (k + 2) - V k) (p (k + 3) - V k) := by
        rw [hq3, cross_comb_right]
        exact comb_nonneg ht0 ht1
          (hV k (k + 2) (k + 3) (by fin_cases k <;> decide) (by fin_cases k <;> decide)).le
          (hV k (k + 2) (k + 4) (by fin_cases k <;> decide) (by fin_cases k <;> decide)).le
      exact fact3 hs0 hs1 (hE k) hE2
        (hV k (k + 1) (k + 2) (by fin_cases k <;> decide) (by fin_cases k <;> decide))
        hM1 hM2 hBk2 hBk
    · -- p (k+3) on the edge V (k+4) V k: the chord from V k runs along that edge
      obtain ⟨t, ht0, ht1, hq3⟩ := seg_param g
      rw [hq3, cross_comb_right, cross_sub_self_right, cross_flip] at hBk
      have hEx := hE (k + 4)
      have e : (k + 4 + 1 : Fin 5) = k := by fin_cases k <;> decide
      rw [e] at hEx
      nlinarith
  · -- p k on the edge V (k+1) V (k+2): the chord from V (k+2) runs along that edge
    obtain ⟨s, hs0, hs1, hq⟩ := seg_param h
    have hBk2 := hall (k + 2)
    rw [e5, hq, cross_comb_right, cross_sub_self_right, cross_flip] at hBk2
    have hEx := hE (k + 1)
    have e : (k + 1 + 1 : Fin 5) = k + 2 := by fin_cases k <;> decide
    rw [e] at hEx
    nlinarith

/-- Lemma 3.6 (rule O), for points strictly right of three lines. -/
theorem no_three_left {d1 d2 d3 Q1 Q2 Q3 O x : ℝ × ℝ}
    (hs : (0 < cross d2 d3 ∧ 0 < cross d3 d1 ∧ 0 < cross d1 d2) ∨
      (cross d2 d3 < 0 ∧ cross d3 d1 < 0 ∧ cross d1 d2 < 0))
    (hO1 : 0 ≤ cross d1 (O - Q1)) (hO2 : 0 ≤ cross d2 (O - Q2)) (hO3 : 0 ≤ cross d3 (O - Q3))
    (hx1 : cross d1 (x - Q1) < 0) (hx2 : cross d2 (x - Q2) < 0) (hx3 : cross d3 (x - Q3) < 0) :
    False := by
  have iden : cross d2 d3 * (cross d1 (x - Q1) - cross d1 (O - Q1))
      + cross d3 d1 * (cross d2 (x - Q2) - cross d2 (O - Q2))
      + cross d1 d2 * (cross d3 (x - Q3) - cross d3 (O - Q3)) = 0 := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  have a1 : cross d1 (x - Q1) - cross d1 (O - Q1) < 0 := by linarith
  have a2 : cross d2 (x - Q2) - cross d2 (O - Q2) < 0 := by linarith
  have a3 : cross d3 (x - Q3) - cross d3 (O - Q3) < 0 := by linarith
  rcases hs with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
  · nlinarith [mul_neg_of_pos_of_neg s1 a1, mul_neg_of_pos_of_neg s2 a2, mul_neg_of_pos_of_neg s3 a3]
  · nlinarith [mul_pos_of_neg_of_neg s1 a1, mul_pos_of_neg_of_neg s2 a2, mul_pos_of_neg_of_neg s3 a3]

/-- Lemma 3.6 (rule O), for points strictly left of three lines. -/
theorem no_three_right {d1 d2 d3 Q1 Q2 Q3 O x : ℝ × ℝ}
    (hs : (0 < cross d2 d3 ∧ 0 < cross d3 d1 ∧ 0 < cross d1 d2) ∨
      (cross d2 d3 < 0 ∧ cross d3 d1 < 0 ∧ cross d1 d2 < 0))
    (hO1 : cross d1 (O - Q1) ≤ 0) (hO2 : cross d2 (O - Q2) ≤ 0) (hO3 : cross d3 (O - Q3) ≤ 0)
    (hx1 : 0 < cross d1 (x - Q1)) (hx2 : 0 < cross d2 (x - Q2)) (hx3 : 0 < cross d3 (x - Q3)) :
    False := by
  have iden : cross d2 d3 * (cross d1 (x - Q1) - cross d1 (O - Q1))
      + cross d3 d1 * (cross d2 (x - Q2) - cross d2 (O - Q2))
      + cross d1 d2 * (cross d3 (x - Q3) - cross d3 (O - Q3)) = 0 := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  have a1 : 0 < cross d1 (x - Q1) - cross d1 (O - Q1) := by linarith
  have a2 : 0 < cross d2 (x - Q2) - cross d2 (O - Q2) := by linarith
  have a3 : 0 < cross d3 (x - Q3) - cross d3 (O - Q3) := by linarith
  rcases hs with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
  · nlinarith [mul_pos s1 a1, mul_pos s2 a2, mul_pos s3 a3]
  · nlinarith [mul_neg_of_neg_of_pos s1 a1, mul_neg_of_neg_of_pos s2 a2, mul_neg_of_neg_of_pos s3 a3]

theorem cross_antisymm (a b : ℝ × ℝ) : cross a b = -cross b a := by
  simp only [cross]; ring

/-- Covering part of Theorem 3.7: a chain whose "all-A" set is excluded by rule A or rule O and
whose "all-B" set is excluded by rule B or rule O covers the pentagon by its five wedges. -/
theorem chain_cover {V p : Fin 5 → ℝ × ℝ} (hV : ConvexPentagon V)
    (hp : ∀ j, OnFarPath V j (p j)) (hA : RuleA V p ∨ PointA V p) (hB : RuleB V p ∨ PointB V p) :
    convexHull ℝ (range V) ⊆ ⋃ i, wedge (V i) (p (i + 2)) (p (i + 3)) := by
  intro x hx
  by_contra hcon
  simp only [mem_iUnion, not_exists] at hcon
  rcases uncovered_cases hV hp hx hcon with hall | hall
  · rcases hA with hr | ⟨m, O, hs, hO⟩
    · exact no_allA_of_rule hV hr hx hall
    · exact no_three_left hs (hO 0) (hO 1) (hO 2) (hall (m 0)) (hall (m 1)) (hall (m 2))
  · rcases hB with hr | ⟨m, O, hs, hO⟩
    · exact no_allB_of_rule hV hr hx hall
    · have h0 := hall (m 0); have h1 := hall (m 1); have h2 := hall (m 2)
      rw [cross_antisymm] at h0 h1 h2
      exact no_three_right hs (hO 0) (hO 1) (hO 2) (by linarith) (by linarith) (by linarith)

end XrayMath.Floodlights
