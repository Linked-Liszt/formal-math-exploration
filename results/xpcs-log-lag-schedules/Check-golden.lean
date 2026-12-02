import Mathlib

namespace GoldenLag
open Finset

/-- Collapse [a,b] to a point while preserving all lengths outside it. -/
private def squash (a b x : ℝ) := max (min x a) (x - (b-a))

private lemma distortion {a b x y : ℝ} (h : a ≤ b) (hxy : x ≤ y) :
    y-x-(b-a) ≤ squash a b y - squash a b x ∧ squash a b y - squash a b x ≤ y-x := by
  unfold squash
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> linarith

/-- Each superincreasing lag forces one contraction, even after earlier
contractions have shortened all surviving lags by up to t in total. -/
private theorem packing (n : ℕ) (s : Finset ℝ) (hne : s.Nonempty) (w : ℕ → ℝ) (t : ℝ)
    (hp : ∀ j < n, 0 ≤ w j)
    (hpos : ∀ i < n, t + ∑ j ∈ range i, w j < w i)
    (hw : ∀ i < n, ∃ a ∈ s, ∃ b ∈ s, w i - t ≤ b-a ∧ b-a ≤ w i) :
    n < s.card := by
  classical
  induction n generalizing s w t with
  | zero => exact card_pos.mpr hne
  | succ n ih =>
    obtain ⟨a, ha, b, hb, hl, hu⟩ := hw 0 (by omega)
    have h := hpos 0 (by omega)
    simp at h
    have hab : a < b := by linarith
    let f := squash a b
    have heq : f a = f b := by
      simp [f, squash, min_eq_right hab.le, max_eq_left (show a-(b-a) ≤ a by linarith)]
    have hcard : (s.image f).card < s.card := by
      apply lt_of_le_of_ne card_image_le
      intro eq
      exact hab.ne ((card_image_iff.mp eq) ha hb heq)
    have hn := ih (s.image f) (hne.image f) (fun i => w (i+1)) (t + w 0) (fun i hi => hp (i+1) (by omega)) (by
      intro i hi
      have H := hpos (i+1) (by omega)
      rw [sum_range_succ'] at H
      linarith) (by
      intro i hi
      obtain ⟨x, hx, y, hy, h1, h2⟩ := hw (i+1) (by omega)
      have H := hpos (i+1) (by omega)
      have hsum : 0 ≤ ∑ j ∈ range (i+1), w j :=
        sum_nonneg (fun j hj => hp j (by have := mem_range.mp hj; omega))
      have hd := distortion hab.le (show x ≤ y by linarith)
      exact ⟨f x, mem_image_of_mem _ hx, f y, mem_image_of_mem _ hy, by dsimp [f]; linarith [hd.1],
        by dsimp [f]; linarith [hd.2]⟩)
    omega

private def rank : ℕ → ℕ
  | 0 => 0
  | i+1 => 2*i+1

/-- K occupied half-open bins with successively r-separated lower edges.
This includes arbitrary integer bin indices, skipped bins and arbitrary scale. -/
theorem orderedBinBound (s : Finset ℝ) (hs : 2 ≤ s.card) (K : ℕ) (r : ℝ)
    (hr : 1 < r) (hg : r + 1 ≤ r*r) (L : ℕ → ℝ)
    (hl : ∀ i, 0 < L i) (hstep : ∀ i, r*L i ≤ L (i+1))
    (hit : ∀ i < K, ∃ a ∈ s, ∃ b ∈ s, L i ≤ b-a ∧ b-a < r*L i) :
    K ≤ 2*s.card-3 := by
  classical
  by_contra! bad
  have hidx : ∀ i < s.card, rank i < K := by
    intro i hi
    cases i <;> simp [rank] <;> omega
  have hex : ∀ i : ℕ, ∃ d : ℝ, i < s.card →
      L (rank i) ≤ d ∧ d < r * L (rank i) ∧ ∃ a ∈ s, ∃ b ∈ s, b-a = d := by
    intro i
    by_cases hi : i < s.card
    · obtain ⟨a, ha, b, hb, h1, h2⟩ := hit _ (hidx i hi)
      exact ⟨_, fun _ => ⟨h1, h2, a, ha, b, hb, rfl⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose w hw using hex
  have hsum (i : ℕ) (hi : i < s.card) : ∑ j ∈ range i, w j < L (rank i) := by
    induction i with
    | zero => simpa using hl (rank 0)
    | succ i ih =>
      have hi' : i < s.card := by omega
      have hu := (hw i hi').2.1
      rw [sum_range_succ]
      cases i with
      | zero => simpa [rank] using hu.trans_le (hstep 0)
      | succ j =>
        let k := rank (j+1)
        have hnext : rank (j+1+1) = k+1+1 := by simp [k, rank]; omega
        rw [hnext]
        have H := ih hi'
        have hmul := mul_le_mul_of_nonneg_left (hstep k) (by linarith : 0 ≤ r)
        have H2 := hstep (k+1)
        have H3 := mul_le_mul_of_nonneg_right hg (hl k).le
        change _ < L k at H
        change _ < r * L k at hu
        nlinarith
  have hh := packing s.card s (card_pos.mp (by omega)) w 0
    (fun i hi => (hl _).le.trans (hw i hi).1)
    (fun i hi => by simpa using (hsum i hi).trans_le (hw i hi).1)
    (fun i hi => by
      obtain ⟨a, ha, b, hb, he⟩ := (hw i hi).2.2
      exact ⟨a, ha, b, hb, by linarith, by linarith⟩)
  omega

#print axioms orderedBinBound

/-- Direct statement for any finite set of hit integer bin indices. -/
theorem goldenBinBound (s : Finset ℝ) (bins : Finset ℤ) (hs : 2 ≤ s.card)
    (τ r : ℝ) (hτ : 0 < τ) (hr : 1 < r) (hg : r + 1 ≤ r*r)
    (hit : ∀ k ∈ bins, ∃ a ∈ s, ∃ b ∈ s, τ*r^k ≤ b-a ∧ b-a < τ*r^(k+1)) :
    bins.card ≤ 2*s.card-3 := by
  classical
  by_cases hn : bins.Nonempty
  · let e := bins.orderEmbOfFin rfl
    let k (i : ℕ) : ℤ := if hi : i < bins.card then e ⟨i,hi⟩ else bins.max' hn + i + 1
    have inc (i : ℕ) : k i + 1 ≤ k (i+1) := by
      by_cases hi : i+1 < bins.card
      · have hi' : i < bins.card := by omega
        simp only [k, dite_eq_left hi, dite_eq_left hi']
        exact e.strictMono (show (⟨i,hi'⟩ : Fin bins.card) < ⟨i+1,hi⟩ by exact Nat.lt_succ_self i)
      · by_cases hi' : i < bins.card
        · simp only [k, dite_eq_right hi, dite_eq_left hi']
          have H := bins.le_max' _ (bins.orderEmbOfFin_mem rfl ⟨i,hi'⟩)
          dsimp [e] at *
          omega
        · simp [k, hi, hi']
    have hr0 : 0 < r := by linarith
    apply orderedBinBound s hs _ r hr hg (fun i => τ*r^(k i)) (by intro; positivity)
    · intro i
      have H := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hr.le (inc i)) hτ.le
      rw [zpow_add_one₀ hr0.ne'] at H
      linarith
    · intro i hi
      have mem : k i ∈ bins := by simp [k, hi, e]
      obtain ⟨a, ha, b, hb, h1, h2⟩ := hit _ mem
      rw [zpow_add_one₀ hr0.ne'] at h2
      exact ⟨a, ha, b, hb, h1, by linarith⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

/-- The two lags from the ceiling of r^(m+2) to frames 0 and 1. -/
theorem ceilingHits (r : ℝ) (hr : 1 < r) (hg : r+1 ≤ r*r) (m : ℕ) :
    let t : ℝ := ⌈r^(m+2)⌉
    (r^(m+2) ≤ t ∧ t < r^(m+3)) ∧ (r^(m+1) ≤ t-1 ∧ t-1 < r^(m+2)) := by
  have h₁ := Int.le_ceil (r^(m+2))
  have h₂ := Int.ceil_lt_add_one (r^(m+2))
  have hp : 1 ≤ r^m := one_le_pow₀ hr.le
  have hgap : 1 ≤ r^(m+2)-r^(m+1) := by
    simp only [pow_succ]
    nlinarith [mul_nonneg (show 0 ≤ r*r-r-1 by linarith) (show 0 ≤ r^m by linarith)]
  have hgap' := mul_le_mul_of_nonneg_right hgap (by linarith : 0 ≤ r)
  simp only [pow_succ] at *
  constructor <;> constructor <;> nlinarith

#print axioms goldenBinBound
#print axioms ceilingHits

/-- Integer-slot construction, with exactly m+2 frames and prefix 0..2m. -/
theorem integerSchedule (r : ℝ) (hr : 1 < r) (hg : r+1 ≤ r*r) (m : ℕ) :
    ∃ s : Finset ℝ, s.card = m+2 ∧ 0 ∈ s ∧ 1 ∈ s ∧
      (∀ x ∈ s, (∃ z : ℤ, x = z) ∧ x < r^(2*m+1)) ∧
      ∀ k ≤ 2*m, ∃ a ∈ s, ∃ b ∈ s, r^k ≤ b-a ∧ b-a < r^(k+1) := by
  classical
  induction m with
  | zero =>
    refine ⟨{0,1}, by norm_num, by simp, by simp, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨⟨0, by norm_num⟩, by simpa using (zero_lt_one.trans hr)⟩
      · exact ⟨⟨1, by norm_num⟩, by simpa using hr⟩
    · intro k hk
      have : k = 0 := by omega
      subst k
      exact ⟨0, by simp, 1, by simp, by norm_num, by simpa using hr⟩
  | succ m ih =>
    obtain ⟨s, hs, h₀, h₁, hint, hhit⟩ := ih
    let t : ℝ := ⌈r^(2*m+2)⌉
    obtain ⟨⟨lo, hi⟩, ⟨prevlo, prevhi⟩⟩ := ceilingHits r hr hg (2*m)
    change r^(2*m+2) ≤ t at lo
    change t < r^(2*m+3) at hi
    have hpow : r^(2*m+1) < r^(2*m+2) := pow_lt_pow_right₀ hr (by omega)
    have hnew : t ∉ s := fun ht => (hint t ht).2.not_ge (hpow.le.trans lo)
    refine ⟨insert t s, by rw [card_insert_of_notMem hnew, hs],
      mem_insert_of_mem h₀, mem_insert_of_mem h₁, ?_, ?_⟩
    · intro x hx
      rw [show 2*(m+1)+1 = 2*m+3 by omega]
      rcases mem_insert.mp hx with rfl | h
      · exact ⟨⟨_, rfl⟩, hi⟩
      · exact ⟨(hint x h).1, (hint x h).2.trans (pow_lt_pow_right₀ hr (by omega))⟩
    · intro k hk
      by_cases old : k ≤ 2*m
      · obtain ⟨a, ha, b, hb, hl, hu⟩ := hhit k old
        exact ⟨a, mem_insert_of_mem ha, b, mem_insert_of_mem hb, hl, hu⟩
      · have cases' : k = 2*m+1 ∨ k = 2*m+2 := by omega
        rcases cases' with rfl | rfl
        · exact ⟨1, mem_insert_of_mem h₁, t, mem_insert_self _ _, prevlo, prevhi⟩
        · exact ⟨0, mem_insert_of_mem h₀, t, mem_insert_self _ _, by simpa using lo, by simpa using hi⟩

#print axioms integerSchedule

/-- The differences of the schedule with consecutive gaps a,b,c. -/
private def lags (a b c : ℝ) : Fin 6 → ℝ := ![a,b,a+b,c,b+c,a+b+c]

set_option maxHeartbeats 600000 in
/-- Sharp converse: one four-frame schedule and six strictly increasing
integer indices, one per pair. Dividing the gaps by τ gives unit scale. -/
theorem belowGolden (r : ℝ) (hr : 1 < r) (hg : r*r < r+1) :
    ∃ a b c τ : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < τ ∧
    ∃ k : Fin 6 → ℤ, StrictMono k ∧ ∀ i, τ*r^(k i) ≤ (![a,b,a+b,c,b+c,a+b+c] : Fin 6 → ℝ) i ∧
      (![a,b,a+b,c,b+c,a+b+c] : Fin 6 → ℝ) i < τ*r^(k i+1) := by
  have h0 : 0 < r := by linarith
  by_cases hc : r^3 ≤ r^2+1
  · let a := r-1
    let b := (1:ℝ)
    let c := r^2
    let τ := r+r^2
    have ht : 0 < τ := by dsimp [τ]; positivity
    let d := lags a b c
    have hp (i : Fin 6) : 0 < d i := by
      fin_cases i <;> simp [d,lags,a,b,c] <;> nlinarith [sq_nonneg r]
    have ex (i : Fin 6) := exists_mem_Ico_zpow (div_pos (hp i) ht) hr
    choose k hk using ex
    have bound (i : Fin 6) : τ*r^(k i) ≤ d i ∧ d i < τ*r^(k i+1) := by
      obtain ⟨hl,hu⟩ := hk i
      constructor
      · simpa [mul_comm] using (le_div_iff₀ ht).mp hl
      · simpa [mul_comm] using (div_lt_iff₀ ht).mp hu
    refine ⟨a,b,c,τ,by dsimp [a]; linarith,one_pos,by dsimp [c]; positivity,ht,k,?_,bound⟩
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    by_cases hlast : i.val = 4
    · have h4 : i = 4 := Fin.ext hlast
      subst i
      have h5 := bound 5
      have h4' := bound 4
      have hd5 : d 5 = τ := by simp [d,lags,a,b,c,τ]
      have hd4 : d 4 < τ := by simp [d,lags,a,b,c,τ]; linarith
      have hneg : k 4 < 0 := by
        by_contra! h
        have H := zpow_le_zpow_right₀ hr.le h
        rw [zpow_zero] at H
        nlinarith [mul_le_mul_of_nonneg_left H ht.le, h4'.1]
      have hnonneg : 0 ≤ k 5 := by
        by_contra! h
        have H := zpow_le_zpow_right₀ hr.le (show k 5+1 ≤ 0 by omega)
        rw [zpow_zero] at H
        nlinarith [mul_le_mul_of_nonneg_left H ht.le,h5.2]
      exact hneg.trans_le hnonneg
    · have hsep : r*d i.castSucc ≤ d i.succ := by
        fin_cases i <;> simp_all [d,lags,a,b,c] <;> nlinarith
      by_contra! h
      have H := zpow_le_zpow_right₀ hr.le (show k i.succ+1 ≤ k i.castSucc+1 by omega)
      rw [zpow_add_one₀ h0.ne' (k i.castSucc)] at H
      nlinarith [mul_le_mul_of_nonneg_left H ht.le,
        mul_le_mul_of_nonneg_left (bound i.castSucc).1 h0.le, (bound i.succ).2]
  · push Not at hc
    let a := r^3-r^2
    let b := r^2
    let c := r^4
    let d := lags a b c
    have ha : 0 < a := by dsimp [a]; nlinarith
    have h1 : 1 < a := by dsimp [a]; linarith
    have ha' : a < r := by dsimp [a]; nlinarith [mul_lt_mul_of_pos_left hg h0]
    have hc5 : r^4+r^2 < r^5 := by nlinarith [mul_lt_mul_of_pos_left hc (sq_pos_of_pos h0)]
    have hd5 : r^5 < r^3+r^4 := by nlinarith [mul_lt_mul_of_pos_left hg (pow_pos h0 3)]
    have hd6 : r^3+r^4 < r^6 := by
      have H : 1+r < r^3 := by nlinarith [mul_pos h0 (sub_pos.mpr hr)]
      nlinarith [mul_lt_mul_of_pos_left H (pow_pos h0 3)]
    have upper (i : Fin 6) : d i ≤ r^(i.val+1) := by
      fin_cases i <;> norm_num [d,lags,a,b,c] at * <;> nlinarith
    have lower (i : Fin 6) : r^i.val < d i := by
      fin_cases i <;> norm_num [d,lags,a,b,c] at * <;>
        nlinarith [mul_pos (sub_pos.mpr hr) (pow_pos h0 2),
          mul_pos (sub_pos.mpr hr) (pow_pos h0 3), mul_pos (sub_pos.mpr hr) h0]
    let ratios := Finset.univ.image (fun i : Fin 6 => d i/r^i.val)
    have hne : ratios.Nonempty := Finset.univ_nonempty.image _
    let τ := ratios.min' hne
    have ht : 1 < τ := by
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (ratios.min'_mem hne)
      change 1 < ratios.min' hne
      rw [←hi,lt_div_iff₀ (pow_pos h0 _),one_mul]
      exact lower i
    refine ⟨a,b,c,τ,ha,by dsimp [b]; positivity,by dsimp [c]; positivity,by linarith,
      fun i => (i.val : ℤ),fun i j h => Int.ofNat_lt.mpr (show i.val < j.val from h),?_⟩
    intro i
    change τ*r^(i.val : ℤ) ≤ d i ∧ d i < τ*r^((i.val : ℤ)+1)
    rw [← Int.natCast_succ, zpow_natCast, zpow_natCast]
    have H : τ ≤ d i/r^i.val := ratios.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact ⟨(le_div_iff₀ (pow_pos h0 _)).mp H,(upper i).trans_lt (by
      simpa only [one_mul] using mul_lt_mul_of_pos_right ht (pow_pos h0 (i.val+1)))⟩

#print axioms belowGolden
end GoldenLag
