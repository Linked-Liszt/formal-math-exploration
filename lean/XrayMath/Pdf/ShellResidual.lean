import XrayMath.Pdf.BinaryShells

namespace XrayMath.Pdf
open Real
noncomputable section
open scoped Classical

def FiniteLevel (Q : Index₂ → ℝ) := ∀ t, {z | Q z = t}.Finite

theorem finiteLevel_row {a s H : ℝ} (ha : 0 < a) (hH : 0 < H) : FiniteLevel (rowForm a s H) := by
  intro t
  obtain ⟨N,hN⟩ := exists_nat_gt (|t|/H+1)
  obtain ⟨M,hM⟩ := exists_nat_gt ((|t|+1+|s| *N)/a)
  refine ((Set.finite_Icc (-(M:ℤ)) M).prod (Set.finite_Icc (-(N:ℤ)) N)).subset ?_
  rintro ⟨i,j⟩ he
  change (a*i+s*j)^2 + H*j^2 = t at he
  have hjs : (j:ℝ)^2 ≤ |t|/H := (le_div_iff₀ hH).mpr (by nlinarith [sq_nonneg (a*i+s*j),le_abs_self t])
  have hj : |(j:ℝ)| ≤ N := by nlinarith [sq_abs (j:ℝ),sq_nonneg (|(j:ℝ)|-1/2)]
  have hd : |a*i+s*j| ≤ |t|+1 := by
    nlinarith [mul_nonneg hH.le (sq_nonneg (j:ℝ)),sq_abs (a*i+s*j),sq_nonneg (|a*i+s*j|-1/2),le_abs_self t]
  have hi : |(i:ℝ)| ≤ M := by
    have h₁ := abs_sub (a*i+s*j) (s*j)
    rw [add_sub_cancel_right,abs_mul,abs_of_pos ha,abs_mul] at h₁
    have h₂ := (div_lt_iff₀ ha).mp hM
    nlinarith [mul_le_mul_of_nonneg_left hj (abs_nonneg s)]
  constructor
  · change -(M:ℤ) ≤ i ∧ i ≤ M; exact_mod_cast abs_le.mp hi
  · change -(N:ℤ) ≤ j ∧ j ≤ N; exact_mod_cast abs_le.mp hj

def massOn (Q : Index₂ → ℝ) (f : Index₂ → ℝ) (t : ℝ) :=
  ∑ᶠ z, if Upper z ∧ Q z = t then f z else 0

theorem massOn_eval {Q : Index₂ → ℝ} {f : Index₂ → ℝ} {t : ℝ} (S : Finset Index₂)
    (cover : ∀ z, Upper z → Q z = t → f z ≠ 0 → z ∈ S) :
    massOn Q f t = ∑ z ∈ S, (if Upper z ∧ Q z = t then f z else 0) := by
  apply finsum_eq_sum_of_support_subset
  intro z hz
  simp only [Function.mem_support,ne_eq,ite_eq_right_iff,not_forall] at hz
  exact cover z hz.choose.1 hz.choose.2 hz.choose_spec

theorem massOn_congr {Q Q' : Index₂ → ℝ} {f g : Index₂ → ℝ} {t : ℝ}
    (h : ∀ z, Upper z → (if Q z = t then f z else 0) = (if Q' z = t then g z else 0)) :
    massOn Q f t = massOn Q' g t := by
  apply finsum_congr
  intro z
  by_cases hu : Upper z <;> simp [hu,h z] 

theorem massOn_add {Q : Index₂ → ℝ} (hf : FiniteLevel Q) (f g : Index₂ → ℝ) (t : ℝ) :
    massOn Q (f+g) t = massOn Q f t + massOn Q g t := by
  let S := (hf t).toFinset
  have ev (u : Index₂ → ℝ) := massOn_eval (f := u) S (fun z _ he _ => (hf t).mem_toFinset.mpr he)
  simp only [ev, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs <;> simp

theorem massOn_nonzero {Q : Index₂ → ℝ} (hf : FiniteLevel Q) {f : Index₂ → ℝ}
    (hn : ∀ z, 0 ≤ f z) {t : ℝ} :
    massOn Q f t ≠ 0 ↔ ∃ z, Upper z ∧ Q z = t ∧ f z ≠ 0 := by
  let S := (hf t).toFinset
  rw [massOn_eval S (fun z _ he _ => (hf t).mem_toFinset.mpr he)]
  constructor
  · intro h
    obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split_ifs at hz with hh
    · exact ⟨z,hh.1,hh.2,hz⟩
    · contradiction
  · rintro ⟨z,hu,he,hz⟩
    apply ne_of_gt
    apply Finset.sum_pos'
    · intros; split_ifs <;> simp [hn]
    · exact ⟨z,(hf t).mem_toFinset.mpr he,by simp [hu,he,lt_of_le_of_ne (hn z) hz.symm]⟩

def onRows (P : Index₂ → Prop) (f : Index₂ → ℝ) (z : Index₂) := if P z then f z else 0

theorem massOn_split {Q : Index₂ → ℝ} (hf : FiniteLevel Q) (P : Index₂ → Prop)
    (f : Index₂ → ℝ) (t : ℝ) :
    massOn Q f t = massOn Q (onRows P f) t + massOn Q (onRows (fun z => ¬ P z) f) t := by
  rw [← massOn_add hf]
  congr 1
  ext z
  by_cases h : P z <;> simp [onRows,h]

theorem massOn_restrict_nonzero {Q : Index₂ → ℝ} (hf : FiniteLevel Q) (P : Index₂ → Prop)
    {f : Index₂ → ℝ} (hn : ∀ z, 0 ≤ f z) {t : ℝ} :
    massOn Q (onRows P f) t ≠ 0 ↔ ∃ z, Upper z ∧ P z ∧ Q z = t ∧ f z ≠ 0 := by
  rw [massOn_nonzero hf (fun z => by unfold onRows; split_ifs <;> simp [hn])]
  simp [onRows]
  grind

theorem mass_le_coordWeight {Q : Index₂ → ℝ} (hf : FiniteLevel Q) {X Y t : ℝ} {z : Index₂}
    (hu : Upper z) (he : Q z = t) : pairMass X Y z ≤ coordWeight Q X Y t := by
  let S := (hf t).toFinset
  rw [coordWeight_eval S (fun z _ he _ => (hf t).mem_toFinset.mpr he)]
  have h := Finset.single_le_sum (f := shellTerm Q X Y t) (fun a _ => shellTerm_nonneg _ _ _ _ a)
    ((hf t).mem_toFinset.mpr he)
  simpa [shellTerm,hu,he] using h

theorem pairMass_angle_congr {X Y U V : ℝ} (hx : (X : Angle) = U) (hy : (Y : Angle) = V) :
    pairMass X Y = pairMass U V := by
  funext z
  have h : ((z.1*X + z.2*Y : ℝ) : Angle) = ((z.1*U + z.2*V : ℝ) : Angle) := by
    simp only [Angle.coe_add,← zsmul_eq_mul,Angle.coe_zsmul,hx,hy]
  simp only [pairMass,Angle.cos_eq_iff_coe_eq_or_eq_neg.mpr (Or.inl h)]

theorem angle_pi_of_extinct {Y : ℝ} (h : cos Y = -1) : (Y : Angle) = π := by
  have := Angle.cos_eq_iff_coe_eq_or_eq_neg.mp (h.trans cos_pi.symm)
  simpa using this

theorem coordWeight_mass (Q : Index₂ → ℝ) (X Y t : ℝ) :
    coordWeight Q X Y t = massOn Q (pairMass X Y) t := rfl

#print axioms finiteLevel_row
#print axioms massOn_split
#print axioms massOn_restrict_nonzero
end
end XrayMath.Pdf
