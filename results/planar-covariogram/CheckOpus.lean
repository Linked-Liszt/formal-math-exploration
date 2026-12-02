import Mathlib

/-!
# SCA-09 planar lattice covariograms: Lean checks (claude-opus-5-5, xhigh, 2026-11-29)

Standalone file; check from `lean/` with
`./capped.sh -m 8G lake env lean ../results/planar-covariogram/CheckOpus.lean`.

Contents.
* `homometric_of_direct`: Proposition 1.1 (a),(b) of Averkov–Langfeld (2016) for finite subsets of
  `ℤ × ℤ`: if the sum of `S` and `T` is direct, so is the sum of `S` and `-T`, and the two sums have
  the same discrete covariogram.  (General theorem, no finiteness of coordinates assumed.)
* `dgn_homometric`: the Daurat–Gérard–Nivat 9-point pair as an instance (directness by `decide`).
* `five_row_core`: the finite case analysis that closes the 2+2 split of the lattice-width-four
  theorem (PROOF-opus.md §4).  The hypotheses are exactly the facts derived on paper there:
  positivity, `m < n`, `p > 0`, the convexity bounds `p ≤ a`, `r ≤ b`, `r > 0`, the sign relation
  between `q` and `r - p`, and the two multiset identities coming from the lag-3 and lag-2
  sine-product identities.  The derivation of these hypotheses from the covariogram is on paper only.
-/

namespace PlanarCovariogramOpus


abbrev Pt := ℤ × ℤ

/-- Discrete covariogram: the number of ordered pairs of points of `K` with difference `u`. -/
def covariogram (K : Finset Pt) (u : Pt) : ℕ :=
  ((K ×ˢ K).filter (fun q => q.1 - q.2 = u)).card

/-- Minkowski sum of two finite sets. -/
def msum (S T : Finset Pt) : Finset Pt := (S ×ˢ T).image (fun q => q.1 + q.2)

/-- Point reflection of a finite set in the origin. -/
def nega (T : Finset Pt) : Finset Pt := T.image (fun t => -t)

/-- The sum of `S` and `T` is direct: every point of `S + T` has exactly one representation. -/
def IsDirect (S T : Finset Pt) : Prop :=
  ∀ s ∈ S, ∀ t ∈ T, ∀ s' ∈ S, ∀ t' ∈ T, s + t = s' + t' → s = s' ∧ t = t'

theorem isDirect_nega {S T : Finset Pt} (h : IsDirect S T) : IsDirect S (nega T) := by
  intro s hs t ht s' hs' t' ht' he
  simp only [nega, Finset.mem_image] at ht ht'
  obtain ⟨t0, ht0, rfl⟩ := ht
  obtain ⟨t1, ht1, rfl⟩ := ht'
  have h2 : s + t1 = s' + t0 := by linear_combination he
  obtain ⟨e1, e2⟩ := h s hs t1 ht1 s' hs' t0 ht0 h2
  exact ⟨e1, by rw [e2]⟩

/-- Pulling the covariogram of a direct sum back to pairs of representations. -/
theorem covariogram_msum {S T : Finset Pt} (h : IsDirect S T) (u : Pt) :
    covariogram (msum S T) u =
      (((S ×ˢ T) ×ˢ (S ×ˢ T)).filter
        (fun q => (q.1.1 + q.1.2) - (q.2.1 + q.2.2) = u)).card := by
  symm
  apply Finset.card_bij (fun q _ => (q.1.1 + q.1.2, q.2.1 + q.2.2))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    simp only [covariogram, msum, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    exact ⟨⟨⟨q.1, ⟨hq.1.1.1, hq.1.1.2⟩, rfl⟩, ⟨q.2, ⟨hq.1.2.1, hq.1.2.2⟩, rfl⟩⟩, hq.2⟩
  · intro q1 hq1 q2 hq2 he
    simp only [Finset.mem_filter, Finset.mem_product] at hq1 hq2
    simp only [Prod.mk.injEq] at he
    obtain ⟨a1, a2⟩ := h _ hq1.1.1.1 _ hq1.1.1.2 _ hq2.1.1.1 _ hq2.1.1.2 he.1
    obtain ⟨b1, b2⟩ := h _ hq1.1.2.1 _ hq1.1.2.2 _ hq2.1.2.1 _ hq2.1.2.2 he.2
    exact Prod.ext (Prod.ext a1 a2) (Prod.ext b1 b2)
  · intro p hp
    simp only [covariogram, msum, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp
    obtain ⟨⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩, hu⟩ := hp
    refine ⟨(x, y), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hx, hy⟩, by rw [ex, ey]; exact hu⟩
    · simp only [ex, ey]

/-- Proposition 1.1 (a),(b) of Averkov–Langfeld (2016): if the sum of `S` and `T` is direct, then
so is the sum of `S` and `-T`, and the two sums have the same covariogram. -/
theorem homometric_of_direct {S T : Finset Pt} (h : IsDirect S T) :
    IsDirect S (nega T) ∧ covariogram (msum S T) = covariogram (msum S (nega T)) := by
  refine ⟨isDirect_nega h, ?_⟩
  funext u
  rw [covariogram_msum h, covariogram_msum (isDirect_nega h)]
  apply Finset.card_bij (fun q _ => ((q.1.1, -q.2.2), (q.2.1, -q.1.2)))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
    simp only [nega, Finset.mem_image]
    refine ⟨⟨⟨hq.1.1.1, ⟨q.2.2, hq.1.2.2, rfl⟩⟩, ⟨hq.1.2.1, ⟨q.1.2, hq.1.1.2, rfl⟩⟩⟩, ?_⟩
    rw [← hq.2]; abel
  · intro q1 _ q2 _ he
    simp only [Prod.mk.injEq, neg_inj] at he
    exact Prod.ext (Prod.ext he.1.1 he.2.2) (Prod.ext he.2.1 he.1.2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, nega, Finset.mem_image] at hp
    obtain ⟨⟨⟨hs, ⟨t0, ht0, e0⟩⟩, ⟨hs', ⟨t1, ht1, e1⟩⟩⟩, hu⟩ := hp
    refine ⟨((p.1.1, t1), (p.2.1, t0)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨hs, ht1⟩, ⟨hs', ht0⟩⟩, ?_⟩
      rw [← hu, ← e0, ← e1]; abel
    · simp only [e0, e1, neg_neg]




section MultisetPerm
variable {α : Type*}

theorem ms2 {x1 x2 y1 y2 : α} (h : x1 ::ₘ x2 ::ₘ (0 : Multiset α) = y1 ::ₘ y2 ::ₘ 0) :
    (x1 = y1 ∧ x2 = y2) ∨ (x1 = y2 ∧ x2 = y1) := by
  have hx1 : x1 ∈ y1 ::ₘ y2 ::ₘ (0 : Multiset α) := h ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx1
  rcases hx1 with rfl | rfl
  · have h' := (Multiset.cons_inj_right x1).mp h
    simp only [Multiset.cons_zero, Multiset.singleton_inj] at h'
    exact Or.inl ⟨rfl, h'⟩
  · rw [Multiset.cons_swap y1] at h
    have h' := (Multiset.cons_inj_right x1).mp h
    simp only [Multiset.cons_zero, Multiset.singleton_inj] at h'
    exact Or.inr ⟨rfl, h'⟩

theorem ms3 {x1 x2 x3 y1 y2 y3 : α}
    (h : x1 ::ₘ x2 ::ₘ x3 ::ₘ (0 : Multiset α) = y1 ::ₘ y2 ::ₘ y3 ::ₘ 0) :
    (x1 = y1 ∧ x2 ::ₘ x3 ::ₘ (0 : Multiset α) = y2 ::ₘ y3 ::ₘ 0) ∨
    (x1 = y2 ∧ x2 ::ₘ x3 ::ₘ (0 : Multiset α) = y1 ::ₘ y3 ::ₘ 0) ∨
    (x1 = y3 ∧ x2 ::ₘ x3 ::ₘ (0 : Multiset α) = y1 ::ₘ y2 ::ₘ 0) := by
  have hx1 : x1 ∈ y1 ::ₘ y2 ::ₘ y3 ::ₘ (0 : Multiset α) := h ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx1
  rcases hx1 with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, (Multiset.cons_inj_right x1).mp h⟩
  · rw [Multiset.cons_swap y1] at h
    exact Or.inr (Or.inl ⟨rfl, (Multiset.cons_inj_right x1).mp h⟩)
  · rw [Multiset.cons_swap y2, Multiset.cons_swap y1] at h
    exact Or.inr (Or.inr ⟨rfl, (Multiset.cons_inj_right x1).mp h⟩)

theorem ms4 {x1 x2 x3 x4 y1 y2 y3 y4 : α}
    (h : x1 ::ₘ x2 ::ₘ x3 ::ₘ x4 ::ₘ (0 : Multiset α) = y1 ::ₘ y2 ::ₘ y3 ::ₘ y4 ::ₘ 0) :
    (x1 = y1 ∧ x2 ::ₘ x3 ::ₘ x4 ::ₘ (0 : Multiset α) = y2 ::ₘ y3 ::ₘ y4 ::ₘ 0) ∨
    (x1 = y2 ∧ x2 ::ₘ x3 ::ₘ x4 ::ₘ (0 : Multiset α) = y1 ::ₘ y3 ::ₘ y4 ::ₘ 0) ∨
    (x1 = y3 ∧ x2 ::ₘ x3 ::ₘ x4 ::ₘ (0 : Multiset α) = y1 ::ₘ y2 ::ₘ y4 ::ₘ 0) ∨
    (x1 = y4 ∧ x2 ::ₘ x3 ::ₘ x4 ::ₘ (0 : Multiset α) = y1 ::ₘ y2 ::ₘ y3 ::ₘ 0) := by
  have hx1 : x1 ∈ y1 ::ₘ y2 ::ₘ y3 ::ₘ y4 ::ₘ (0 : Multiset α) := h ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx1
  rcases hx1 with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl, (Multiset.cons_inj_right x1).mp h⟩
  · rw [Multiset.cons_swap y1] at h
    exact Or.inr (Or.inl ⟨rfl, (Multiset.cons_inj_right x1).mp h⟩)
  · rw [Multiset.cons_swap y2, Multiset.cons_swap y1] at h
    exact Or.inr (Or.inr (Or.inl ⟨rfl, (Multiset.cons_inj_right x1).mp h⟩))
  · rw [Multiset.cons_swap y3, Multiset.cons_swap y2, Multiset.cons_swap y1] at h
    exact Or.inr (Or.inr (Or.inr ⟨rfl, (Multiset.cons_inj_right x1).mp h⟩))

end MultisetPerm

/-- The finite core of the five-row (2+2) mirror case.  Variables: row lengths `m a c b n`
(bottom to top), doubled centre displacements `0 p q r 0` of the five rows from the mirror axis.
Hypotheses: positivity, `m < n`, `p > 0` (choice of orientation), `r > 0` (lag-3 Taylor
coefficient), the convexity bounds `p ≤ a`, `r ≤ b`, `q ≠ 0` with the sign of `q` equal to the sign
of `r - p` (lag-2 Taylor coefficient), and the two multiset identities obtained from the lag-3
and lag-2 sine-product identities, with `u = |q|`, `v = |r - p|`. -/
theorem five_row_core (m a c b n p q r : ℤ)
    (hm : 0 < m) (ha : 0 < a) (hc : 0 < c) (hb : 0 < b) (hn : 0 < n) (hmn : m < n)
    (hp : 0 < p) (hpa : p ≤ a) (hr : 0 < r) (hrb : r ≤ b)
    (hsign : (0 < q ∧ p < r) ∨ (q < 0 ∧ r < p))
    (h3 : r ::ₘ m ::ₘ b ::ₘ (0 : Multiset ℤ) = p ::ₘ a ::ₘ n ::ₘ 0)
    (h2 : (2 * |q|) ::ₘ (2 * c) ::ₘ (n - m) ::ₘ (2 * (m + n)) ::ₘ (0 : Multiset ℤ) =
          (2 * |r - p|) ::ₘ (2 * a) ::ₘ (2 * b) ::ₘ (m + n) ::ₘ 0) : False := by
  rcases hsign with ⟨hq, hpr⟩ | ⟨hq, hpr⟩
  · rw [abs_of_pos hq, abs_of_pos (by linarith : (0:ℤ) < r - p)] at h2
    rcases ms3 h3 with ⟨e1, h3'⟩ | ⟨e1, h3'⟩ | ⟨e1, h3'⟩ <;>
    rcases ms2 h3' with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    rcases ms4 h2 with ⟨f1, h2'⟩ | ⟨f1, h2'⟩ | ⟨f1, h2'⟩ | ⟨f1, h2'⟩ <;>
    rcases ms3 h2' with ⟨f2, h2''⟩ | ⟨f2, h2''⟩ | ⟨f2, h2''⟩ <;>
    rcases ms2 h2'' with ⟨f3, f4⟩ | ⟨f3, f4⟩ <;>
    omega
  · rw [abs_of_neg hq, abs_of_neg (by linarith : r - p < 0)] at h2
    rcases ms3 h3 with ⟨e1, h3'⟩ | ⟨e1, h3'⟩ | ⟨e1, h3'⟩ <;>
    rcases ms2 h3' with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    rcases ms4 h2 with ⟨f1, h2'⟩ | ⟨f1, h2'⟩ | ⟨f1, h2'⟩ | ⟨f1, h2'⟩ <;>
    rcases ms3 h2' with ⟨f2, h2''⟩ | ⟨f2, h2''⟩ | ⟨f2, h2''⟩ <;>
    rcases ms2 h2'' with ⟨f3, f4⟩ | ⟨f3, f4⟩ <;>
    omega



/-! ### An instance: the Daurat–Gérard–Nivat pair (as identified after Bianchi's Example 6.5) -/

def dgnS : Finset Pt := {(0, 0), (2, -1), (1, -2)}
def dgnT : Finset Pt := {(0, 0), (1, 0), (0, 1)}

theorem dgn_direct : IsDirect dgnS dgnT := by unfold IsDirect; decide

theorem dgn_card : (msum dgnS dgnT).card = 9 ∧ (msum dgnS (nega dgnT)).card = 9 := by decide

theorem dgn_homometric : covariogram (msum dgnS dgnT) = covariogram (msum dgnS (nega dgnT)) :=
  (homometric_of_direct dgn_direct).2

#print axioms homometric_of_direct
#print axioms dgn_homometric
#print axioms five_row_core

end PlanarCovariogramOpus
