import XrayMath.Pdf.ShellResidual

namespace XrayMath.Pdf
open Real
open scoped Classical
noncomputable section

def centeredForm (A H : ℝ) (z : Index₂) := A*(z.1+z.2/2)^2+H*z.2^2

theorem finiteLevel_centered {A H : ℝ} (ha : 0 < A) (hh : 0 < H) : FiniteLevel (centeredForm A H) := by
  have he : centeredForm A H = rowForm (√A) (√A/2) H := by
    ext z
    unfold centeredForm rowForm
    rw [show √A*z.1+√A/2*z.2 = √A*(z.1+z.2/2) by ring,mul_pow,sq_sqrt ha.le]
  rw [he]; exact finiteLevel_row (sqrt_pos.mpr ha) hh

theorem pi_mass (i j : ℤ) (X : ℝ) : pairMass π X (i,j) =
    2*(1+(if Even i then 1 else -1)*cos (j*X)) := by
  simp [pairMass,cos_add,cos_int_mul_pi,neg_one_zpow_eq_ite]

private def reflectRow (z : Index₂) : Index₂ := (-z.1-z.2,z.2)

private theorem reflect_form (A H : ℝ) (z : Index₂) :
    centeredForm A H (reflectRow z) = centeredForm A H z := by
  simp only [reflectRow,centeredForm,Int.cast_sub,Int.cast_neg]; ring

/-- With a half-period on the horizontal generator, differences on odd rows
cancel in reflected pairs. This specific shell reaches only rows 0, 1 and 2. -/
theorem centered_even_shell {A H X Y : ℝ} (ha : 0 < A) (hh : 0 < H)
    (he : coordWeight (centeredForm A H) π X (4*H) = coordWeight (centeredForm A H) π Y (4*H)) :
    cos (2*X) = cos (2*Y) := by
  let Q := centeredForm A H
  let t := 4*H
  let f := pairMass π X - pairMass π Y
  have hf := finiteLevel_centered ha hh
  have hz : massOn Q f t = 0 := by
    have h := massOn_add (Q := Q) hf f (pairMass π Y) t
    rw [show f+pairMass π Y = pairMass π X from sub_add_cancel ..,← coordWeight_mass,
      ← coordWeight_mass,he] at h
    linarith
  let oddRow (z : Index₂) := z.2 = 1
  let T := (hf t).toFinset
  let g := onRows oddRow f
  let G (z : Index₂) := if Upper z ∧ Q z = t then g z else 0
  have hrT (z : Index₂) : reflectRow z ∈ T ↔ z ∈ T := by
    simp only [T,Set.Finite.mem_toFinset,Q,Set.mem_ofPred_eq,reflect_form]
  have hrG (z : Index₂) : G (reflectRow z) = -G z := by
    obtain ⟨i,j⟩ := z
    by_cases hj : j = 1
    · subst j
      have hpar : Even (-i-1) ↔ ¬ Even i := by rw [Int.even_iff,Int.even_iff]; omega
      have heq : Q (-i-1,1) = Q (i,1) := reflect_form A H (i,1)
      by_cases he : Q (i,1) = t <;> by_cases hp : Even i <;>
        simp [G,g,onRows,reflectRow,Upper,oddRow,f,pi_mass,heq,he,hpar,hp] <;> ring
    · simp [G,g,onRows,oddRow,reflectRow,hj]
  have hOdd : massOn Q g t = 0 := by
    rw [massOn_eval T (fun _ _ he _ => (hf t).mem_toFinset.mpr he)]
    change ∑ z ∈ T, G z = 0
    have hperm : (∑ z ∈ T, G z) = ∑ z ∈ T, -G z := by
      apply Finset.sum_nbij' reflectRow reflectRow
      · exact fun z hz => (hrT z).mpr hz
      · exact fun z hz => (hrT z).mpr hz
      · intro z _; ext <;> simp [reflectRow]
      · intro z _; ext <;> simp [reflectRow]
      · intro z _; rw [hrG,neg_neg]
    rw [Finset.sum_neg_distrib] at hperm
    linarith
  rw [massOn_split hf oddRow,show massOn Q (onRows oddRow f) t = 0 from hOdd,zero_add] at hz
  rw [massOn_eval {(-1,2)} (fun ⟨i,j⟩ hu he hv => by
    change 0 < j ∨ j = 0 ∧ 0 < i at hu
    change A*((i:ℝ)+j/2)^2+H*j^2 = 4*H at he
    have hj₁ : j ≠ 1 := by intro h; simp [onRows,oddRow,h] at hv
    have hj₀ : j ≠ 0 := by intro h; simp [f,onRows,h,pi_mass] at hv
    have hj₂ : j ≤ 2 := by
      by_contra! h
      have h₃ : (3:ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
      have hs : (9:ℝ) ≤ (j:ℝ)^2 := by nlinarith [sq_nonneg ((j:ℝ)-3)]
      nlinarith [mul_le_mul_of_nonneg_left hs hh.le,mul_nonneg ha.le (sq_nonneg ((i:ℝ)+j/2))]
    have : j = 2 := by omega
    subst j
    norm_num at he
    have hs : ((i:ℝ)+1)^2 = 0 := by
      exact (mul_eq_zero.mp (show A*((i:ℝ)+1)^2 = 0 by linarith)).resolve_left ha.ne'
    have hi : i = -1 := by exact_mod_cast (show (i:ℝ) = -1 by nlinarith)
    simp [hi])] at hz
  norm_num [Q,t,centeredForm,Upper,onRows,oddRow,f,pi_mass] at hz
  linarith [hz (mul_comm ..)]

#print axioms centered_even_shell
end
end XrayMath.Pdf
