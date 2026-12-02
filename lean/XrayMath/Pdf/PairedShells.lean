import XrayMath.Pdf.ShellResidual
import XrayMath.Pdf.LowShells

namespace XrayMath.Pdf
open Real
open scoped Classical
noncomputable section

theorem finiteLevel_paired {C : ℝ} (h : 0 < C) (h' : C < 4) : FiniteLevel (pairedForm C) := by
  have he : pairedForm C = rowForm (√C) (√C/2) (1-C/4) := by
    funext z
    unfold pairedForm rowForm
    rw [show √C*z.1+√C/2*z.2 = √C*(z.1+z.2/2) by ring,mul_pow,sq_sqrt h.le]
  rw [he]; exact finiteLevel_row (sqrt_pos.mpr h) (by linarith)

def pairedUnits : Finset Index₂ := {(0,1),(-1,1)}

def pairedOff (C X t : ℝ) := massOn (pairedForm C) (onRows (· ∉ pairedUnits) (pairMass π X)) t

theorem paired_split {C : ℝ} (h : 0 < C) (h' : C < 4) (X t : ℝ) :
    coordWeight (pairedForm C) π X t = (if t = 1 then 4 else 0) + pairedOff C X t := by
  rw [coordWeight_mass,massOn_split (finiteLevel_paired h h') (· ∈ pairedUnits)]
  congr 1
  rw [massOn_eval pairedUnits (fun z _ _ hz => by
    by_contra hn; simp [onRows,hn] at hz)]
  have h₁ : pairedForm C (0,1) = 1 := by unfold pairedForm; push_cast; ring
  have h₂ : pairedForm C (-1,1) = 1 := by unfold pairedForm; push_cast; ring
  by_cases he : t = 1 <;> norm_num [pairedUnits,onRows,Upper,pairMass,h₁,h₂,he,Ne.symm,
    show -π+X = X-π by ring, cos_sub_pi] <;> ring

theorem pairedOff_nonzero {C X t : ℝ} (hc : 0 < C) (hc' : C < 4) :
    pairedOff C X t ≠ 0 ↔ t ∈ pairedResidual C X := by
  rw [pairedOff,massOn_restrict_nonzero (finiteLevel_paired hc hc') _ (pairMass_nonneg π X)]
  constructor
  · rintro ⟨⟨j,i⟩,hu,hn,he,hv⟩
    exact ⟨i,j,hu,by simp [pairedUnits] at hn; omega,
      by simpa [pairMass,add_comm] using hv,by rw [← he]; unfold pairedForm; ring⟩
  · rintro ⟨i,j,hu,hn,hv,he⟩
    exact ⟨(j,i),hu,by simp [pairedUnits]; omega,by rw [he]; unfold pairedForm; ring,
      by simpa [pairMass,add_comm] using hv⟩

theorem pairedOff_least {C X : ℝ} (hc : 1/4 ≤ C) (hc' : C < 1) (hx : cos X ≠ 1) :
    IsLeast {t | pairedOff C X t ≠ 0} (min (4*C) (1+2*C)) := by
  have he : {t | pairedOff C X t ≠ 0} = pairedResidual C X := by
    ext; exact pairedOff_nonzero (by linarith) (by linarith)
  rw [he]; exact pairedResidual_least hc hc' hx

/-- Includes the tie 4C = 1+2C. -/
theorem pairedOff_low {C X t : ℝ} (hc : 1/4 ≤ C) (hc' : C < 1)
    (ht : t ≤ min (4*C) (1+2*C)) :
    pairedOff C X t = (if 4*C=t then 4 else 0) + (if 1+2*C=t then 4 else 0) := by
  have hp : 0 < C := by linarith
  have ht₀ := ht.trans (min_le_left ..)
  have ht₁ := ht.trans (min_le_right ..)
  unfold pairedOff
  rw [massOn_eval {(2,0),(1,1),(-2,1)} (fun ⟨i,j⟩ hu he hv => by
    have hn : (i,j) ∉ pairedUnits := by intro h; simp [onRows,h] at hv
    change 0 < j ∨ j = 0 ∧ 0 < i at hu
    change C*((i:ℝ)+j/2)^2+(1-C/4)*j^2 = t at he
    have hj0 : 0 ≤ j := by omega
    have hj1 : j ≤ 1 := by
      by_contra! h
      have hh := two_le_sq_of_two_le (show 2 ≤ j by omega)
      nlinarith [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ 1-C/4),
        mul_nonneg hp.le (sq_nonneg ((i:ℝ)+j/2))]
    interval_cases j
    · norm_num at he
      have hi₀ : 0 < i := by omega
      have hi : i ≤ 2 := by
        by_contra! h
        have hr : (3:ℝ) ≤ i := by exact_mod_cast (show 3 ≤ i by omega)
        have hs : (9:ℝ) ≤ (i:ℝ)^2 := by nlinarith [sq_nonneg ((i:ℝ)-3)]
        nlinarith [mul_le_mul_of_nonneg_left hs hp.le]
      interval_cases i
      · norm_num [onRows,pairMass] at hv
      · simp
    · norm_num at he
      have hh : ((i:ℝ)+1/2)^2 ≤ (3/2:ℝ)^2 := by
        apply le_of_mul_le_mul_left (a := C) _ hp
        nlinarith
      have ha := abs_le.mp ((sq_le_sq).mp hh)
      norm_num at ha
      have hi0 : -2 ≤ i := by exact_mod_cast (show (-2:ℝ) ≤ i by linarith [ha.1])
      have hi1 : i ≤ 1 := by exact_mod_cast (show (i:ℝ) ≤ 1 by linarith [ha.2])
      interval_cases i <;> simp_all [pairedUnits])]
  have h₀ : pairedForm C (2,0) = 4*C := by unfold pairedForm; push_cast; ring
  have h₁ : pairedForm C (1,1) = 1+2*C := by unfold pairedForm; push_cast; ring
  have h₂ : pairedForm C (-2,1) = 1+2*C := by unfold pairedForm; push_cast; ring
  have hcos : cos (-2*π+X) = cos X := by rw [show -2*π+X=X-2*π by ring,cos_sub_two_pi]
  have hcos' : cos (-(2*π)+X) = cos X := by convert hcos using 2 <;> ring
  norm_num [hcos',onRows,pairedUnits,pairMass,Upper,h₀,h₁,h₂,hcos,show π+X=X+π by ring]
  split_ifs <;> ring

theorem paired_special {C X : ℝ} (hc : 0 < C) (hc' : C < 4) (hx : sin X ≠ 0) :
    pairedOff C X (4-C) ≠ 0 := by
  apply (pairedOff_nonzero hc hc').mpr
  refine ⟨2,-1,by norm_num,by norm_num,?_,by push_cast; ring⟩
  have he : cos (2*X) ≠ 1 := by
    rw [cos_two_mul]
    intro h; apply hx; nlinarith [sin_sq_add_cos_sq X]
  norm_num [show 2*X+-π=2*X-π by ring,cos_sub_pi]
  exact fun h => he (by linarith)

theorem paired_at_three {X : ℝ} (hx : sin X ≠ 0) : 4 < coordWeight (pairedForm 1) π X 3 := by
  let S : Finset Index₂ := {(1,1),(-2,1),(-1,2)}
  have hf := finiteLevel_paired (C := 1) (by norm_num) (by norm_num) 3
  let T := hf.toFinset
  have sub : S ⊆ T := by
    intro z hz
    apply hf.mem_toFinset.mpr
    simp [S] at hz
    rcases hz with rfl | rfl | rfl <;> norm_num [pairedForm]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := shellTerm (pairedForm 1) π X 3) sub
    (fun z _ _ => shellTerm_nonneg _ _ _ _ z)
  rw [coordWeight_eval T (fun z _ he _ => hf.mem_toFinset.mpr he)]
  apply lt_of_lt_of_le _ hle
  have hcos : cos (-2*π+X) = cos X := by rw [show -2*π+X=X-2*π by ring,cos_sub_two_pi]
  have hcos' : cos (-(2*π)+X) = cos X := by convert hcos using 2 <;> ring
  norm_num [hcos',S,shellTerm,Upper,pairedForm,pairMass,hcos,show π+X=X+π by ring,
    show -π+2*X=2*X-π by ring,cos_two_mul]
  nlinarith [sin_sq_add_cos_sq X,sq_pos_of_ne_zero hx]

#print axioms pairedOff_low
#print axioms paired_at_three
end
end XrayMath.Pdf
