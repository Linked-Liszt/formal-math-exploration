import XrayMath.GhostGeneral.Statement

namespace XrayMath.GhostGeneral
noncomputable section

def weight (L : ℤ) (h : ℕ → ℚ) (i : ℕ) : ℤ := L * padicValRat 2 (h i) + i

/-- A least minimizing index, omitting zero coefficients (valuation infinity). -/
def Pivot (L : ℤ) (h : ℕ → ℚ) (k J : ℕ) : Prop :=
  J ≤ k ∧ h J ≠ 0 ∧ ∀ i ≤ k, h i ≠ 0 →
    weight L h J ≤ weight L h i ∧ (i < J → weight L h J < weight L h i)

theorem val_sum_ge {α : Type*} (s : Finset α) (f : α → ℚ) (z : ℤ)
    (hs : ∀ i ∈ s, f i ≠ 0 → z ≤ padicValRat 2 (f i)) (hne : ∑ i ∈ s, f i ≠ 0) :
    z ≤ padicValRat 2 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hne ⊢
    by_cases h : f a = 0
    · simp_all
    by_cases h' : ∑ i ∈ s, f i = 0
    · simpa [h'] using hs a (by simp) h
    exact (le_min (hs a (by simp) h) (ih (fun i hi => hs i (by simp [hi])) h')).trans
      (padicValRat.min_le_padicValRat_add hne)

theorem unique_term {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℚ) (a : α)
    (ha : f a ≠ 0) (least : ∀ b, b ≠ a → f b ≠ 0 → padicValRat 2 (f a) < padicValRat 2 (f b)) :
    ∑ i, f i ≠ 0 := by
  intro zero
  have eqneg : ∑ i ∈ Finset.univ.erase a, f i = -f a := by
    have := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)
    linarith
  have := val_sum_ge (Finset.univ.erase a) f (padicValRat 2 (f a)+1)
    (fun i hi hn => least i (Finset.mem_erase.mp hi).1 hn)
    (eqneg ▸ neg_ne_zero.mpr ha)
  rw [eqneg, padicValRat.neg] at this
  omega

/-- Use the pivot antidiagonal against a putative column dependence. In one row
its distinguished term has strictly smaller valuation than every competitor. -/
theorem weighted_pivot {L : ℤ} (pos : 0 < L) {h : ℕ → ℚ} {k J d s : ℕ} (pivot : Pivot L h k J) (hd : d ≤ k)
    (sc : s ≤ d+1) (sr : s ≤ k-d+1) (sl : s ≤ J+1) (sh : s ≤ k-J+1) :
    s ≤ (hankel h k d).rank := by
  classical
  obtain ⟨hJ,hn,hmin⟩ := pivot
  let b := J-(k-d)
  let col (j : Fin s) : Fin (d+1) := ⟨b+j, by dsimp [b]; omega⟩
  let M := (hankel h k d).submatrix id col
  have inj : Function.Injective M.mulVecLin := by
    apply (LinearMap.ker_eq_bot.mp ?_)
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    by_contra ne
    let S := Finset.univ.filter (fun j => c j ≠ 0)
    have sn : S.Nonempty := by
      by_contra! e
      apply ne
      ext j
      by_contra hj
      have mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
      simp [e] at mem
    let cost (j : Fin s) : ℤ := L * padicValRat 2 (c j) - j.val
    obtain ⟨l,hl,hcheap⟩ := S.exists_min_image cost sn
    let T := S.filter (fun j => cost j = cost l)
    have tn : T.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨hl,rfl⟩⟩
    let j := T.max' tn
    have hj := Finset.mem_filter.mp (T.max'_mem tn)
    have cj : c j ≠ 0 := (Finset.mem_filter.mp hj.1).2
    let row : Fin (k-d+1) := ⟨J-(b+j), by dsimp [b]; omega⟩
    let ix (t : Fin s) := row.val + (col t).val
    have atj : ix j = J := by dsimp [ix,row,col,b]; omega
    let f (t : Fin s) := h (ix t) * c t
    have fj : f j ≠ 0 := by simpa [f,atj] using mul_ne_zero hn cj
    apply unique_term f j fj _ (congrFun hc row)
    intro t ht ft
    obtain ⟨ht₁,ht₂⟩ := mul_ne_zero_iff.mp ft
    have ts : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht₂⟩
    have cheap := hcheap t ts
    have tie : cost t = cost l → t ≤ j :=
      fun e => Finset.le_max' T t (Finset.mem_filter.mpr ⟨ts,e⟩)
    have hk : ix t ≤ k := by dsimp [ix]; have := row.isLt; have := (col t).isLt; omega
    obtain ⟨hw,strict⟩ := hmin _ hk ht₁
    have idx : (ix t : ℤ) - t.val = (J : ℤ) - j.val := by
      rw [← atj]; dsimp [ix,col]; ring
    have hstrict : cost l < cost t ∨ weight L h J < weight L h (ix t) := by
      by_cases eq : cost t = cost l
      · right
        have lt := lt_of_le_of_ne (tie eq) ht
        exact strict (by change t.val < j.val at lt; omega)
      · exact Or.inl (lt_of_le_of_ne cheap (Ne.symm eq))
    dsimp [f]
    rw [atj,padicValRat.mul hn cj,padicValRat.mul ht₁ ht₂]
    have equal : cost j = cost l := hj.2
    simp only [cost,weight] at equal cheap hw hstrict
    apply lt_of_mul_lt_mul_left (a := L) _ pos.le
    rw [mul_add,mul_add]
    omega
  have rank := LinearMap.finrank_range_of_inj inj
  rw [Matrix.finrank_range_mulVecLin] at rank
  simpa [M,rank] using (show M.rank ≤ (hankel h k d).rank from Matrix.rank_submatrix_le ..)

#print axioms weighted_pivot
end
end XrayMath.GhostGeneral
