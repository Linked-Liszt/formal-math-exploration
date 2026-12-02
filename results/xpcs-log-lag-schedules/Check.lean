import Mathlib

/-!
# EXP-03 (run W4-C, 2026-11-29): the schedule {0} ∪ {4^j : j < N - 1} hits every octave bin 0, …, 2N - 4

Times are natural numbers (frame slots, τ₀ = 1). A lag `b - a` (a < b, both in the schedule) lies in octave bin `k`
when `2^k ≤ b - a < 2^(k+1)`. `schedule_covers` says every bin `k < 2N - 3` contains a lag of the N-point
schedule `schedule N` (which has exactly N points for N ≥ 1). This is the lower bound f₁(N, 2) ≥ 2N - 3 of the
lead; the matching upper bound is proved on paper only (PROOF.md, Theorem 1). `density` is the density lemma of
that paper proof (r = 2, natural-number times), the step where r ≥ 2 is used.
-/

/-- The N-frame schedule {0, 1, 4, 16, …, 4^(N-2)}. -/
def schedule (N : ℕ) : Finset ℕ := insert 0 ((Finset.range (N - 1)).image (fun j => 4 ^ j))

/-- Lag `d` lies in octave bin `k`. -/
def InOctave (k d : ℕ) : Prop := 2 ^ k ≤ d ∧ d < 2 ^ (k + 1)

lemma two_pow_two_mul (j : ℕ) : 2 ^ (2 * j) = 4 ^ j := by
  rw [pow_mul]; norm_num

lemma pow4_mem {N j : ℕ} (h : j < N - 1) : 4 ^ j ∈ schedule N :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr h, rfl⟩)

theorem schedule_covers (N k : ℕ) (hk : k < 2 * N - 3) :
    ∃ a ∈ schedule N, ∃ b ∈ schedule N, a < b ∧ InOctave k (b - a) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · -- bin 2j: the lag 4^j - 0
    have h1 := two_pow_two_mul j
    have h2 : 2 ^ (2 * j + 1) = 2 ^ (2 * j) * 2 := pow_succ 2 (2 * j)
    have h3 : 0 < 4 ^ j := by positivity
    refine ⟨0, Finset.mem_insert_self _ _, 4 ^ j, pow4_mem (by omega), h3, ?_, ?_⟩ <;> omega
  · -- bin 2j+1: the lag 4^(j+1) - 4^j = 3 · 4^j
    have h1 := two_pow_two_mul j
    have h2 : 2 ^ (2 * j + 1) = 2 ^ (2 * j) * 2 := pow_succ 2 (2 * j)
    have h2' : 2 ^ (2 * j + 1 + 1) = 2 ^ (2 * j + 1) * 2 := pow_succ 2 (2 * j + 1)
    have h3 : 0 < 4 ^ j := by positivity
    have h4 : 4 ^ (j + 1) = 4 ^ j * 4 := pow_succ 4 j
    refine ⟨4 ^ j, pow4_mem (by omega), 4 ^ (j + 1), pow4_mem (by omega), by omega, ?_, ?_⟩ <;> omega

/-- The schedule has exactly N frames (N ≥ 1). -/
theorem schedule_card (N : ℕ) (hN : 1 ≤ N) : (schedule N).card = N := by
  unfold schedule
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (Nat.pow_right_injective (by norm_num : 2 ≤ 4)),
    Finset.card_range]
  · omega
  · simp


/-- Density lemma of PROOF.md (r = 2, natural-number times). If every point of `Y` below `M` has a later point of
`Y` at most `g` further on, then every octave bin `k` with `g ≤ 2^k` and `m + 2^k ≤ M` contains a lag `z - m` of
`Y`, measured from the least point `m`. -/
theorem density (Y : Finset ℕ) (g k m M : ℕ) (hm : m ∈ Y) (hM : M ∈ Y)
    (hstep : ∀ y ∈ Y, y < M → ∃ y' ∈ Y, y < y' ∧ y' ≤ y + g)
    (hg : g ≤ 2 ^ k) (hk : m + 2 ^ k ≤ M) :
    ∃ z ∈ Y, m < z ∧ InOctave k (z - m) := by
  classical
  have hpos : 0 < 2 ^ k := by positivity
  have hZne : (Y.filter (fun y => m + 2 ^ k ≤ y)).Nonempty := ⟨M, Finset.mem_filter.mpr ⟨hM, hk⟩⟩
  obtain ⟨hzY, hzk⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hZne)
  set z := (Y.filter (fun y => m + 2 ^ k ≤ y)).min' hZne with hz
  have hzM : z ≤ M := Finset.min'_le _ M (Finset.mem_filter.mpr ⟨hM, hk⟩)
  have hWne : (Y.filter (fun y => y < z)).Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, by omega⟩⟩
  obtain ⟨hyY, hyz⟩ := Finset.mem_filter.mp (Finset.max'_mem _ hWne)
  set y := (Y.filter (fun y => y < z)).max' hWne with hy
  have hy_lt : y < m + 2 ^ k := by
    by_contra h
    rw [not_lt] at h
    have : z ≤ y := Finset.min'_le _ y (Finset.mem_filter.mpr ⟨hyY, h⟩)
    omega
  obtain ⟨y', hy'Y, hyy', hy'g⟩ := hstep y hyY (by omega)
  have hzy' : z ≤ y' := by
    by_contra h
    rw [not_le] at h
    have : y' ≤ y := Finset.le_max' _ y' (Finset.mem_filter.mpr ⟨hy'Y, h⟩)
    omega
  have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
  exact ⟨z, hzY, by omega, by omega, by omega⟩


/-- Number of frame pairs of `X` whose lag lies in octave bin `k`. -/
def pairsInOctave (X : Finset ℕ) (k : ℕ) : ℕ :=
  ((X ×ˢ X).filter (fun p => p.1 < p.2 ∧ 2 ^ k ≤ p.2 - p.1 ∧ p.2 - p.1 < 2 ^ (k + 1))).card

/-- Multiplicity 3: seven frames, exactly three pairs in each of the octaves 0, …, 6 (all 21 pairs used, so no
7-frame schedule has 8 such octaves). -/
theorem witness_m3 : ∀ k < 7, pairsInOctave {0, 1, 2, 3, 8, 18, 66} k = 3 := by decide

/-- Multiplicity 2: six frames, at least two pairs in each of the octaves 0, …, 6. -/
theorem witness_m2 : ∀ k < 7, 2 ≤ pairsInOctave {0, 1, 2, 5, 17, 65} k := by decide

#print axioms schedule_covers
#print axioms schedule_card
#print axioms density
#print axioms witness_m3
#print axioms witness_m2
