/-
results/five-floodlights/Check.lean  (standalone; check from lean/ with
  ./capped.sh -m 8G lake env lean ../results/five-floodlights/Check.lean)

What is formal here (no sorry, no native_decide; axioms printed at the end):
* `sliding_cover`: for every strictly convex pentagon `V` and every choice of points `p j` on the
  two edges at `V j`, with at least one `p j` on the edge towards `V (j-1)` and at least one on the
  edge towards `V (j+1)`, the five wedges at `V i` between the rays towards `p (i+2)` and `p (i+3)`
  cover the convex hull.  `opposite_triangles_cover` is the case `p = V`.
* `dot_ge_of_mem`: two points in one floodlight of aperture `α ≤ π` subtend an angle at most `α`
  at its apex (the soundness lemma behind the witness-set lower bound checked in verify.py).
* `pstar_convex`: the hypotheses of `sliding_cover` are satisfiable (the integer pentagon P*).

What is NOT formal: that a wedge between two rays with angle ≤ π/5 is contained in a floodlight
`light V θ (π/5)` (elementary; PROOF.md), the existence of good sliders for every pentagon (open),
and the exhaustive witness search for the π/6 lower bound (exact Python, verify.py).
-/
import Mathlib

open Real Set

namespace FiveFloodlights

/-- `cross a b = a.1 * b.2 - a.2 * b.1`, the signed area of the parallelogram on `a`, `b`. -/
def cross (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

/-- The closed wedge with apex `V` between the ray towards `a` and the ray towards `b`. -/
def wedge (V a b : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ cross (a - V) (x - V) ∧ 0 ≤ cross (x - V) (b - V)}

/-- Strict convexity, vertices `V 0, …, V 4` counterclockwise: whenever `j` comes strictly after `i`
and `k` strictly after `j` in the cyclic order starting at `i`, the triple `V i, V j, V k` is
positively oriented. -/
def StrictlyConvexCCW (V : Fin 5 → ℝ × ℝ) : Prop :=
  ∀ i j k : Fin 5, 0 < (j - i).val → (j - i).val < (k - i).val →
    0 < cross (V j - V i) (V k - V i)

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
theorem edge_nonneg {V : Fin 5 → ℝ × ℝ} (hV : StrictlyConvexCCW V) {x : ℝ × ℝ}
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

/-! ### The sliding-pentagram covering theorem -/

/-- **Sliding-pentagram covering theorem.** Let `V 0, …, V 4` be a strictly convex pentagon
(counterclockwise). For each `j` pick `p j` on one of the two edges at `V j` (between `V j` and
`V (j-1)`, "behind", or between `V j` and `V (j+1)`, "ahead"). If at least one `p j` is behind and
at least one is ahead, then the five wedges with apex `V i` between the rays towards `p (i+2)` and
`p (i+3)` cover the pentagon. -/
theorem sliding_cover (V p : Fin 5 → ℝ × ℝ) (hV : StrictlyConvexCCW V)
    (hp : ∀ j, p j ∈ segment ℝ (V j) (V (j - 1)) ∨ p j ∈ segment ℝ (V j) (V (j + 1)))
    (hbehind : ∃ j, p j ∈ segment ℝ (V j) (V (j - 1)))
    (hahead : ∃ k, p k ∈ segment ℝ (V k) (V (k + 1))) :
    convexHull ℝ (range V) ⊆ ⋃ i, wedge (V i) (p (i + 2)) (p (i + 3)) := by
  intro x hx
  by_contra hcon
  simp only [mem_iUnion, not_exists] at hcon
  have hAB : ∀ i, cross (p (i + 2) - V i) (x - V i) < 0 ∨ cross (x - V i) (p (i + 3) - V i) < 0 := by
    intro i
    have h := hcon i
    simp only [wedge, mem_ofPred_eq, not_and_or, not_le] at h
    exact h
  have hE := edge_nonneg hV hx
  -- Fact 1 for every i : not (B i and A (i+1))
  have F1 : ∀ i : Fin 5, cross (x - V i) (p (i + 3) - V i) < 0 →
      ¬ cross (p (i + 1 + 2) - V (i + 1)) (x - V (i + 1)) < 0 := by
    intro i h1 h2
    have e12 : (i + 1 + 2 : Fin 5) = i + 3 := by fin_cases i <;> decide
    rw [e12] at h2
    rcases hp (i + 3) with hb | ha
    · obtain ⟨s, hs0, hs1, hq⟩ := seg_param' hb
      have e3 : (i + 3 - 1 : Fin 5) = i + 2 := by fin_cases i <;> decide
      rw [e3] at hq
      rw [hq] at h1 h2
      have hEx := hE (i + 2)
      have e4 : (i + 2 + 1 : Fin 5) = i + 3 := by fin_cases i <;> decide
      rw [e4] at hEx
      exact fact1 hs0 hs1 hEx
        (hV (i + 2) (i + 3) i (by fin_cases i <;> decide) (by fin_cases i <;> decide))
        (hV (i + 2) (i + 3) (i + 1) (by fin_cases i <;> decide) (by fin_cases i <;> decide))
        (hV (i + 2) i (i + 1) (by fin_cases i <;> decide) (by fin_cases i <;> decide))
        (hV (i + 3) i (i + 1) (by fin_cases i <;> decide) (by fin_cases i <;> decide)) h1 h2
    · obtain ⟨s, hs0, hs1, hq⟩ := seg_param ha
      have e3 : (i + 3 + 1 : Fin 5) = i + 4 := by fin_cases i <;> decide
      rw [e3] at hq
      rw [hq] at h1 h2
      have hEx := hE (i + 3)
      rw [e3] at hEx
      exact fact1 hs0 hs1 hEx
        (hV (i + 3) (i + 4) i (by fin_cases i <;> decide) (by fin_cases i <;> decide))
        (hV (i + 3) (i + 4) (i + 1) (by fin_cases i <;> decide) (by fin_cases i <;> decide))
        (hV (i + 3) i (i + 1) (by fin_cases i <;> decide) (by fin_cases i <;> decide))
        (hV (i + 4) i (i + 1) (by fin_cases i <;> decide) (by fin_cases i <;> decide)) h1 h2
  -- the position of p (j+2) seen from V j, and of p (k+3) seen from V k (used by Facts 2 and 3)
  have L2 : ∀ j : Fin 5, 0 ≤ cross (p (j + 2) - V j) (V (j - 2) - V j) ∧
      0 < cross (p (j + 2) - V j) (V (j - 1) - V j) := by
    intro j
    have em2 : (j - 2 : Fin 5) = j + 3 := by fin_cases j <;> decide
    have em1 : (j - 1 : Fin 5) = j + 4 := by fin_cases j <;> decide
    rw [em2, em1]
    rcases hp (j + 2) with hb | ha
    · obtain ⟨t, ht0, ht1, hq⟩ := seg_param' hb
      have e : (j + 2 - 1 : Fin 5) = j + 1 := by fin_cases j <;> decide
      rw [e] at hq; rw [hq, cross_comb_left, cross_comb_left]
      -- p = (1-t) V(j+1) + t V(j+2)
      exact ⟨comb_nonneg ht0 ht1
          (hV j (j + 1) (j + 3) (by fin_cases j <;> decide) (by fin_cases j <;> decide)).le
          (hV j (j + 2) (j + 3) (by fin_cases j <;> decide) (by fin_cases j <;> decide)).le,
        comb_pos ht0 ht1
          (hV j (j + 1) (j + 4) (by fin_cases j <;> decide) (by fin_cases j <;> decide))
          (hV j (j + 2) (j + 4) (by fin_cases j <;> decide) (by fin_cases j <;> decide))⟩
    · obtain ⟨t, ht0, ht1, hq⟩ := seg_param ha
      have e : (j + 2 + 1 : Fin 5) = j + 3 := by fin_cases j <;> decide
      rw [e] at hq; rw [hq, cross_comb_left, cross_comb_left]
      -- p = (1-t) V(j+2) + t V(j+3)
      refine ⟨comb_nonneg ht0 ht1
          (hV j (j + 2) (j + 3) (by fin_cases j <;> decide) (by fin_cases j <;> decide)).le
          (cross_self _).symm.le, ?_⟩
      exact comb_pos ht0 ht1
          (hV j (j + 2) (j + 4) (by fin_cases j <;> decide) (by fin_cases j <;> decide))
          (hV j (j + 3) (j + 4) (by fin_cases j <;> decide) (by fin_cases j <;> decide))
  have M3 : ∀ k : Fin 5, 0 < cross (V (k + 1) - V k) (p (k + 3) - V k) ∧
      0 ≤ cross (V (k + 2) - V k) (p (k + 3) - V k) := by
    intro k
    rcases hp (k + 3) with hb | ha
    · obtain ⟨t, ht0, ht1, hq⟩ := seg_param' hb
      have e : (k + 3 - 1 : Fin 5) = k + 2 := by fin_cases k <;> decide
      rw [e] at hq; rw [hq, cross_comb_right, cross_comb_right]
      -- p = (1-t) V(k+2) + t V(k+3)
      refine ⟨comb_pos ht0 ht1
          (hV k (k + 1) (k + 2) (by fin_cases k <;> decide) (by fin_cases k <;> decide))
          (hV k (k + 1) (k + 3) (by fin_cases k <;> decide) (by fin_cases k <;> decide)),
        comb_nonneg ht0 ht1 (cross_self _).symm.le
          (hV k (k + 2) (k + 3) (by fin_cases k <;> decide) (by fin_cases k <;> decide)).le⟩
    · obtain ⟨t, ht0, ht1, hq⟩ := seg_param ha
      have e : (k + 3 + 1 : Fin 5) = k + 4 := by fin_cases k <;> decide
      rw [e] at hq; rw [hq, cross_comb_right, cross_comb_right]
      -- p = (1-t) V(k+3) + t V(k+4)
      exact ⟨comb_pos ht0 ht1
          (hV k (k + 1) (k + 3) (by fin_cases k <;> decide) (by fin_cases k <;> decide))
          (hV k (k + 1) (k + 4) (by fin_cases k <;> decide) (by fin_cases k <;> decide)),
        comb_nonneg ht0 ht1
          (hV k (k + 2) (k + 3) (by fin_cases k <;> decide) (by fin_cases k <;> decide)).le
          (hV k (k + 2) (k + 4) (by fin_cases k <;> decide) (by fin_cases k <;> decide)).le⟩
  -- The cyclic argument: one B forces all B; otherwise all A.
  by_cases hB : ∃ i, cross (x - V i) (p (i + 3) - V i) < 0
  · obtain ⟨i, hi⟩ := hB
    have step : ∀ m : Fin 5, cross (x - V m) (p (m + 3) - V m) < 0 →
        cross (x - V (m + 1)) (p (m + 1 + 3) - V (m + 1)) < 0 := by
      intro m hm
      rcases hAB (m + 1) with h | h
      · exact absurd h (F1 m hm)
      · exact h
    have hall : ∀ m : Fin 5, cross (x - V m) (p (m + 3) - V m) < 0 := by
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
    obtain ⟨k, hk⟩ := hahead
    obtain ⟨s, hs0, hs1, hq⟩ := seg_param hk
    have hBk := hall k
    have hBk2 := hall (k + 2)
    have e5 : (k + 2 + 3 : Fin 5) = k := by fin_cases k <;> decide
    rw [e5, hq] at hBk2
    have hE2 := hE (k + 1)
    have e11 : (k + 1 + 1 : Fin 5) = k + 2 := by fin_cases k <;> decide
    rw [e11] at hE2
    exact fact3 hs0 hs1 (hE k) hE2
      (hV k (k + 1) (k + 2) (by fin_cases k <;> decide) (by fin_cases k <;> decide))
      (M3 k).1 (M3 k).2 hBk2 hBk
  · push Not at hB
    have hall : ∀ m : Fin 5, cross (p (m + 2) - V m) (x - V m) < 0 := by
      intro m
      rcases hAB m with h | h
      · exact h
      · exact absurd h (not_lt.mpr (hB m))
    obtain ⟨j, hj⟩ := hbehind
    obtain ⟨s, hs0, hs1, hq⟩ := seg_param hj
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
    exact fact2 hs0 hs1 hE1 hE2
      (hV (j - 2) (j - 1) j (by fin_cases j <;> decide) (by fin_cases j <;> decide))
      (L2 j).1 (L2 j).2 hA1 hA2

/-- The case `p = V`: the five "vertex-to-opposite-edge" triangles cover every convex pentagon. -/
theorem opposite_triangles_cover (V : Fin 5 → ℝ × ℝ) (hV : StrictlyConvexCCW V) :
    convexHull ℝ (range V) ⊆ ⋃ i, wedge (V i) (V (i + 2)) (V (i + 3)) :=
  sliding_cover V V hV (fun _ => Or.inl (left_mem_segment ℝ _ _))
    ⟨0, left_mem_segment ℝ _ _⟩ ⟨0, left_mem_segment ℝ _ _⟩

/-! ### Floodlights (the objects of the problem) -/

/-- The closed floodlight with apex `V`, aimed at angle `θ`, of aperture `α`:
all points `V + r (cos φ, sin φ)` with `r ≥ 0` and `θ ≤ φ ≤ θ + α`. -/
def light (V : ℝ × ℝ) (θ α : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ r φ : ℝ, 0 ≤ r ∧ θ ≤ φ ∧ φ ≤ θ + α ∧ p = (V.1 + r * cos φ, V.2 + r * sin φ)}

/-- The convex polygon with vertices `V` can be illuminated by placing one floodlight of
aperture `α` at each vertex and aiming them suitably.  (The open problem: is
`Illuminable V (π / 5)` true for every convex pentagon `V`?) -/
def Illuminable {n : ℕ} (V : Fin n → ℝ × ℝ) (α : ℝ) : Prop :=
  ∃ θ : Fin n → ℝ, convexHull ℝ (Set.range V) ⊆ ⋃ i, light (V i) (θ i) α

/-- Two points in one floodlight of aperture `α ≤ π` subtend an angle at most `α` at its apex:
`(p - V)·(q - V) ≥ cos α · |p - V| · |q - V|`, with the lengths as nonnegative square roots. -/
theorem dot_ge_of_mem {V p q : ℝ × ℝ} {θ α : ℝ} (hαπ : α ≤ π)
    (hp : p ∈ light V θ α) (hq : q ∈ light V θ α) :
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ (p.1 - V.1) ^ 2 + (p.2 - V.2) ^ 2 = r ^ 2 ∧
      (q.1 - V.1) ^ 2 + (q.2 - V.2) ^ 2 = s ^ 2 ∧
      cos α * (r * s) ≤ (p.1 - V.1) * (q.1 - V.1) + (p.2 - V.2) * (q.2 - V.2) := by
  obtain ⟨r, φ, hr, hφ1, hφ2, rfl⟩ := hp
  obtain ⟨s, ψ, hs, hψ1, hψ2, rfl⟩ := hq
  refine ⟨r, s, hr, hs, ?_, ?_, ?_⟩
  · simp only [add_sub_cancel_left]
    have := sin_sq_add_cos_sq φ
    linear_combination r ^ 2 * this
  · simp only [add_sub_cancel_left]
    have := sin_sq_add_cos_sq ψ
    linear_combination s ^ 2 * this
  · simp only [add_sub_cancel_left]
    have hd : |φ - ψ| ≤ α := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hc : cos α ≤ cos (φ - ψ) := by
      rw [← cos_abs (φ - ψ)]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hαπ hd
    have hrs : 0 ≤ r * s := mul_nonneg hr hs
    calc cos α * (r * s) ≤ cos (φ - ψ) * (r * s) := mul_le_mul_of_nonneg_right hc hrs
      _ = r * cos φ * (s * cos ψ) + r * sin φ * (s * sin ψ) := by rw [cos_sub]; ring

/-! ### Satisfiability of the hypotheses: the integer pentagon P* -/

/-- P* = (16,-6), (9,5), (-2,1), (-1,-8), (5,-13). -/
def Pstar : Fin 5 → ℝ × ℝ := ![(16, -6), (9, 5), (-2, 1), (-1, -8), (5, -13)]

theorem pstar_convex : StrictlyConvexCCW Pstar := by
  intro i j k h1 h2
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact absurd h1 (by decide)
    | exact absurd h2 (by decide)
    | (simp [cross, Pstar]; norm_num)

#print axioms sliding_cover
#print axioms opposite_triangles_cover
#print axioms dot_ge_of_mem
#print axioms pstar_convex

end FiveFloodlights
