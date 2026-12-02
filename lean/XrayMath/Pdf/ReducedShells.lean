import XrayMath.Pdf.ShellResidual

namespace XrayMath.Pdf
open Real
open scoped Classical
noncomputable section

theorem reduced_square (B H : ℝ) (z : Index₂) :
    reducedForm B H z = (z.1+B*z.2/2)^2 + (H-B^2/4)*z.2^2 := by simp only [reducedForm,gramForm]; ring

theorem finiteLevel_reduced {B H : ℝ} (hB : 0 ≤ B) (hB' : B ≤ 1) (hH : 1 ≤ H) :
    FiniteLevel (reducedForm B H) := by
  have he : reducedForm B H = rowForm 1 (B/2) (H-B^2/4) := by
    funext z; rw [reduced_square]; unfold rowForm; ring
  rw [he]; exact finiteLevel_row one_pos (by nlinarith [mul_nonneg hB (sub_nonneg.mpr hB')])

def fixedOff (B H X Y t : ℝ) := massOn (reducedForm B H) (onRows (fun z => ¬horizontal z) (pairMass X Y)) t

private def fixedAxis (B H X Y t : ℝ) := massOn (reducedForm B H) (onRows horizontal (pairMass X Y)) t

private theorem fixed_split {B H : ℝ} (hB : 0 ≤ B) (hB' : B ≤ 1) (hH : 1 ≤ H) (X Y t : ℝ) :
    coordWeight (reducedForm B H) X Y t = fixedAxis B H X Y t + fixedOff B H X Y t :=
  massOn_split (finiteLevel_reduced hB hB' hH) horizontal _ _

private theorem axis_one (B H X Y : ℝ) : fixedAxis B H X Y 1 = 2*(1+cos X) := by
  unfold fixedAxis
  rw [massOn_eval {(1,0)} (fun ⟨i,j⟩ hu he hv => by
    have hj : j = 0 := by by_contra h; simp [onRows,horizontal,h] at hv
    subst j
    have hi : 0 < i := by simpa [Upper] using hu
    norm_num [gramForm] at he
    rcases he with h | h
    · simp [h]
    · have hh : (0:ℝ) < i := by exact_mod_cast hi
      linarith)]
  norm_num [onRows,Upper,horizontal,gramForm,pairMass]

private theorem axis_empty {t : ℝ} (ht : 1 < t) (h4 : t < 4) (B H X Y : ℝ) :
    fixedAxis B H X Y t = 0 := by
  unfold fixedAxis
  rw [massOn_eval ∅ (fun ⟨i,j⟩ hu he hv => by
    have hj : j = 0 := by by_contra h; simp [onRows,horizontal,h] at hv
    subst j
    have hi : 0 < i := by simpa [Upper] using hu
    norm_num [gramForm] at he
    by_cases h : i = 1
    · simp [h] at he; linarith
    · linarith [two_le_sq_of_two_le (show 2 ≤ i by omega)]),Finset.sum_empty]

theorem off_eq_of_cos {B H X Y U V t : ℝ} (hB : 0 ≤ B) (hB' : B ≤ 1) (hH : 1 ≤ H)
    (hx : cos X = cos U) (he : coordWeight (reducedForm B H) X Y t = coordWeight (reducedForm B H) U V t) :
    fixedOff B H X Y t = fixedOff B H U V t := by
  have axis : fixedAxis B H X Y t = fixedAxis B H U V t := by
    apply massOn_congr
    rintro ⟨i,j⟩ _
    by_cases h : j = 0
    · subst j
      have hm : cos ((i:ℝ)*X) = cos ((i:ℝ)*U) := by
        apply Angle.cos_eq_iff_coe_eq_or_eq_neg.mpr
        rw [← zsmul_eq_mul,← zsmul_eq_mul,Angle.coe_zsmul,Angle.coe_zsmul]
        rcases Angle.cos_eq_iff_coe_eq_or_eq_neg.mp hx with h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr (by rw [h,smul_neg])
      simp [onRows,horizontal,pairMass,hm]
    · simp [onRows,horizontal,h]
  rw [fixed_split hB hB' hH,fixed_split hB hB' hH,axis] at he
  exact add_left_cancel he

/-- Three row-one pairs suffice up to the first possible row-two or outer
row-one index. The formula adds every pair independently at ties. -/
theorem fixedOff_low {B H t : ℝ} (hB : 0 ≤ B) (hB' : B ≤ 1) (hH : 1 ≤ H)
    (h₂ : t < 4*H-B^2) (hout : t < H+4-2*B) (X Y : ℝ) :
    fixedOff B H X Y t =
      (if H=t then 2*(1+cos Y) else 0) +
      (if H+1-B=t then 2*(1+cos (Y-X)) else 0) +
      (if H+1+B=t then 2*(1+cos (X+Y)) else 0) := by
  unfold fixedOff
  rw [massOn_eval {(0,1),(-1,1),(1,1)} (fun ⟨i,j⟩ hu he hv => by
    have hj : 0 < j := by
      by_contra! hh
      have : j = 0 := by simp [Upper] at hu; omega
      simp [onRows,horizontal,this] at hv
    have hj1 : j = 1 := by
      by_contra h
      rw [reduced_square] at he
      have hs := two_le_sq_of_two_le (show 2 ≤ j by omega)
      have hp : 0 ≤ H-B^2/4 := by nlinarith [mul_nonneg hB (sub_nonneg.mpr hB')]
      dsimp only at he
      nlinarith [mul_le_mul_of_nonneg_left hs hp,sq_nonneg ((i:ℝ)+B*j/2)]
    subst j
    norm_num [gramForm] at he
    have lo : -1 ≤ i := by
      by_contra! h
      have hh : (i:ℝ) ≤ -2 := by exact_mod_cast (show i ≤ -2 by omega)
      nlinarith [mul_nonneg (show 0 ≤ -(i:ℝ)-2 by linarith) (show 0 ≤ -(i:ℝ)+2-B by linarith)]
    have hi : i ≤ 1 := by
      by_contra! h
      have hh : (2:ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
      nlinarith [mul_nonneg hB (by linarith : 0 ≤ (i:ℝ)),two_le_sq_of_two_le (show 2 ≤ i by omega)]
    interval_cases i <;> simp)]
  have h₁ : reducedForm B H (-1,1) = H+1-B := by simp [gramForm]; ring
  have h₀ : reducedForm B H (0,1) = H := by simp [gramForm]
  have hp : reducedForm B H (1,1) = H+1+B := by simp [gramForm]; ring
  norm_num [onRows,horizontal,Upper,pairMass,h₁,h₀,hp,show -X+Y = Y-X by ring]
  ring

theorem fixedOff_at_height {B H : ℝ} (hB : 0 ≤ B) (hB' : B ≤ 1) (hH : 1 ≤ H) (X Y : ℝ) :
    fixedOff B H X Y H = 2*(1+cos Y) + (if B=1 then 2*(1+cos (Y-X)) else 0) := by
  rw [fixedOff_low hB hB' hH (by nlinarith [mul_nonneg hB (sub_nonneg.mpr hB')]) (by linarith)]
  simp [show H+1-B=H ↔ B=1 by constructor <;> intro <;> linarith,
    show H+1+B≠H by linarith]

theorem fixed_first {B H : ℝ} (hB : 0 ≤ B) (hB' : B ≤ 1) (hH : 1 < H) (X Y : ℝ) :
    coordWeight (reducedForm B H) X Y 1 = 2*(1+cos X) := by
  rw [fixed_split hB hB' hH.le,axis_one,fixedOff_low hB hB' hH.le
    (by nlinarith [mul_nonneg hB (sub_nonneg.mpr hB')]) (by linarith)]
  simp [show H≠1 by linarith,show H+1-B≠1 by linarith,show H+1+B≠1 by linarith]

theorem fixed_diagonal {B H : ℝ} (hB : 0 < B) (hB' : B < 1) (hH : 1 ≤ H) (X Y : ℝ) :
    fixedOff B H X Y (H+1-B) = 2*(1+cos (Y-X)) := by
  rw [fixedOff_low hB.le hB'.le hH (by nlinarith [mul_nonneg hB.le (sub_nonneg.mpr hB'.le)]) (by linarith)]
  simp [show H≠H+1-B by linarith,show H+1+B≠H+1-B by linarith]

theorem equal_first {B : ℝ} (hB : 0 ≤ B) (hB' : B ≤ 1) (X Y : ℝ) :
    coordWeight (reducedForm B 1) X Y 1 =
      2*(1+cos X)+2*(1+cos Y)+(if B=1 then 2*(1+cos (Y-X)) else 0) := by
  rw [fixed_split hB hB' le_rfl,axis_one,fixedOff_at_height hB hB' le_rfl]; ring

/-- Both diagonals of an equal-sided cell. At B=0 the two radii coincide. -/
theorem equal_diagonals {B : ℝ} (hB : 0 ≤ B) (hB' : B < 1) (X Y : ℝ) :
    coordWeight (reducedForm B 1) X Y (2-B) =
        2*(1+cos (Y-X))+(if B=0 then 2*(1+cos (X+Y)) else 0) ∧
    coordWeight (reducedForm B 1) X Y (2+B) =
        (if B=0 then 2*(1+cos (Y-X)) else 0)+2*(1+cos (X+Y)) := by
  have sq := mul_nonneg hB (sub_nonneg.mpr hB'.le)
  have ev {t : ℝ} (hl : 1<t) (ht : t≤2+B) := (fixed_split hB hB'.le (le_refl 1) X Y t).trans
    (congrArg₂ (·+·) (axis_empty hl (by linarith) B 1 X Y)
      (fixedOff_low hB hB'.le (le_refl 1) (by nlinarith) (by linarith) X Y))
  constructor
  · rw [ev (by linarith) (by linarith)]
    norm_num [show 1≠2-B by linarith,show 2+B=2-B ↔ B=0 by constructor <;> intro <;> linarith]
  · rw [ev (by linarith) (le_refl _)]
    norm_num [show 1≠2+B by linarith,show 2-B=2+B ↔ B=0 by constructor <;> intro <;> linarith]

#print axioms fixedOff_low
#print axioms equal_diagonals
end
end XrayMath.Pdf
