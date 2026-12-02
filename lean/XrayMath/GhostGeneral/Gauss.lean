import XrayMath.GhostGeneral.Pivot

namespace XrayMath.GhostGeneral
open Polynomial
noncomputable section

/-- A positive multiple of the valuation plus an integral tilt times the exponent. -/
def cost (L t : ℤ) (A : ℚ[X]) (i : ℕ) := L * padicValRat 2 (A.coeff i) + t*i

def FloorCost (L t z : ℤ) (A : ℚ[X]) : Prop := ∀ i, A.coeff i ≠ 0 → z ≤ cost L t A i

private theorem sum_cost {L : ℤ} (pos : 0 < L) {α : Type*} (s : Finset α) (f : α → ℚ) (z : ℤ)
    (h : ∀ a ∈ s, f a ≠ 0 → z ≤ L * padicValRat 2 (f a))
    (hn : ∑ a ∈ s, f a ≠ 0) : z ≤ L * padicValRat 2 (∑ a ∈ s, f a) := by
  classical
  let S := s.filter (fun i => f i ≠ 0)
  have nonempty : S.Nonempty := by
    by_contra! empty
    apply hn
    apply Finset.sum_eq_zero
    intro i hi
    by_contra nz
    have mem : i ∈ S := Finset.mem_filter.mpr ⟨hi,nz⟩
    simp [empty] at mem
  obtain ⟨i,hi,least⟩ := S.exists_min_image (fun j => padicValRat 2 (f j)) nonempty
  have val := val_sum_ge s f _ (fun j hj nz => least j (Finset.mem_filter.mpr ⟨hj,nz⟩)) hn
  exact (h i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2).trans
    (mul_le_mul_of_nonneg_left val pos.le)

theorem floor_mul {L : ℤ} (pos : 0 < L) {t z u : ℤ} {A B : ℚ[X]} (ha : FloorCost L t z A) (hb : FloorCost L t u B) :
    FloorCost L t (z+u) (A*B) := by
  intro n hn
  unfold cost
  rw [coeff_mul] at hn ⊢
  apply (sub_le_iff_le_add).mp
  apply sum_cost pos _ _ _ _ hn
  rintro ⟨i,j⟩ hij hne
  obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp hne
  have e : i+j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  subst n
  rw [padicValRat.mul hi hj, Nat.cast_add, mul_add]
  have := ha i hi
  have := hb j hj
  unfold cost at *
  dsimp only at *
  linarith

def MinimumAt (L t : ℤ) (A : ℚ[X]) (i : ℕ) : Prop :=
  A.coeff i ≠ 0 ∧ FloorCost L t (cost L t A i) A ∧
    ∀ j, j < i → A.coeff j ≠ 0 → cost L t A i < cost L t A j

theorem minimum_exists (L t : ℤ) {A : ℚ[X]} (hne : A ≠ 0) : ∃ i, MinimumAt L t A i := by
  classical
  have sn := A.support_nonempty.mpr hne
  obtain ⟨l,hl,least⟩ := A.support.exists_min_image (cost L t A) sn
  let S := A.support.filter (fun i => cost L t A i = cost L t A l)
  have ne : S.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨hl,rfl⟩⟩
  let i := S.min' ne
  have hi := Finset.mem_filter.mp (S.min'_mem ne)
  refine ⟨i,mem_support_iff.mp hi.1,fun j hj => hi.2 ▸ least j (mem_support_iff.mpr hj),?_⟩
  intro j lt hj
  rw [hi.2]
  refine lt_of_le_of_ne (least j (mem_support_iff.mpr hj)) fun eq => ?_
  exact lt.not_ge (Finset.min'_le S j (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hj,eq.symm⟩))

/-- The coefficient at the sum of the least minimizing indices has exactly
the sum of their costs. All other summands in that coefficient cost more. -/
theorem cost_mul_at {L : ℤ} (pos : 0 < L) {t : ℤ} {A B : ℚ[X]} {i j : ℕ}
    (ha : MinimumAt L t A i) (hb : MinimumAt L t B j) :
    (A*B).coeff (i+j) ≠ 0 ∧ cost L t (A*B) (i+j) = cost L t A i + cost L t B j := by
  classical
  let S := Finset.HasAntidiagonal.antidiagonal (i+j)
  let a : S := ⟨(i,j),Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
  let f (b : S) := A.coeff b.val.1 * B.coeff b.val.2
  have fa : f a ≠ 0 := mul_ne_zero ha.1 hb.1
  have strict (b : S) (ne : b ≠ a) (nz : f b ≠ 0) :
      padicValRat 2 (f a) < padicValRat 2 (f b) := by
    obtain ⟨⟨x,y⟩,hxy⟩ := b
    have eq : x+y = i+j := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
    have diff : x ≠ i ∨ y ≠ j := by
      by_contra! hh
      apply ne
      exact Subtype.ext (Prod.ext hh.1 hh.2)
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp nz
    change padicValRat 2 (_*_) < padicValRat 2 (_*_)
    rw [padicValRat.mul ha.1 hb.1,padicValRat.mul hx hy]
    have h₁ := ha.2.1 x hx
    have h₂ := hb.2.1 y hy
    have h₃ : cost L t A i < cost L t A x ∨ cost L t B j < cost L t B y :=
      (show x < i ∨ y < j by omega).imp (fun h => ha.2.2 _ h hx) (fun h => hb.2.2 _ h hy)
    have he : t*(x : ℤ)+t*y = t*i+t*j := by rw [← mul_add,← mul_add]; congr 1; exact_mod_cast eq
    unfold cost at *
    dsimp only [a] at *
    apply lt_of_mul_lt_mul_left (a := L) _ pos.le
    rw [mul_add,mul_add]
    omega
  have eq : (A*B).coeff (i+j) = ∑ b, f b := by
    rw [coeff_mul]
    exact (Finset.sum_attach S (fun b => A.coeff b.1 * B.coeff b.2)).symm
  have ne := unique_term f a fa strict
  refine ⟨eq ▸ ne,?_⟩
  have ve : padicValRat 2 (∑ b, f b) = padicValRat 2 (f a) := by
    have split := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)
    by_cases hz : ∑ b ∈ Finset.univ.erase a, f b = 0
    · rw [← split,hz,add_zero]
    rw [← split]
    apply padicValRat.add_eq_of_lt (split ▸ ne) fa hz
    exact val_sum_ge _ _ _ (fun b h nz => strict b (Finset.mem_erase.mp h).1 nz) hz
  unfold cost
  rw [eq,ve,show f a = _ from rfl,padicValRat.mul ha.1 hb.1,Nat.cast_add]
  ring

end
end XrayMath.GhostGeneral
