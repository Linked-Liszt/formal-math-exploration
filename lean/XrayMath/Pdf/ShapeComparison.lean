import XrayMath.Pdf.ShellComparison
import XrayMath.Pdf.SmallPrimitive
import XrayMath.Pdf.PrimitiveRows

namespace XrayMath.Pdf
open Real
open scoped Classical
noncomputable section

theorem genuine_row_visible {X Y : ℝ} (hg : GenuineAngles X Y) :
    1+cos Y ≠ 0 ∨ 1+cos (Y-X) ≠ 0 := by
  by_contra! hn
  have hy := angle_pi_of_extinct (show cos Y = -1 by linarith [hn.1])
  have hdiff := angle_pi_of_extinct (show cos (Y-X) = -1 by linarith [hn.2])
  rw [Angle.coe_sub,hy] at hdiff
  have hx : (X : Angle) = 0 := by simpa using hdiff
  rcases hg with h | h
  · exact h (by simpa only [Angle.sin_coe,Angle.sin_zero] using congrArg Angle.sin hx)
  · exact h (by simpa only [Angle.sin_coe,sin_pi] using congrArg Angle.sin hy)

private theorem support_primitive {K s X Y t : ℝ} (hk : 0 < K) :
    t ∈ primitiveSupport (√K) s X Y ↔ 0 < t ∧ coordWeight (rowForm 1 s K) X Y t ≠ 0 := by
  rw [coordWeight_mass,massOn_nonzero (finiteLevel_row one_pos hk) (pairMass_nonneg X Y)]
  have hQ (i j : ℤ) : ((i:ℝ)+j*s)^2+(j*√K)^2 = rowForm 1 s K (i,j) := by
    simp [rowForm,mul_pow,sq_sqrt hk.le]; ring
  constructor
  · rintro ⟨i,j,ht,hv,he⟩
    rw [hQ] at he
    refine ⟨ht,?_⟩
    by_cases hu : Upper (i,j)
    · exact ⟨(i,j),hu,he.symm,by simpa [pairMass] using hv⟩
    · have hne : i ≠ 0 ∨ j ≠ 0 := by
        by_contra! hn
        simp [hn,rowForm] at he
        linarith
      refine ⟨(-i,-j),by simp [Upper] at hu ⊢; omega,?_,?_⟩
      · rw [he]; simp [rowForm]; ring
      · simpa [pairMass,← neg_add_rev,add_comm] using hv
  · rintro ⟨ht,⟨i,j⟩,_,he,hv⟩
    exact ⟨i,j,ht,by simpa [pairMass] using hv,(hQ i j ▸ he).symm⟩

theorem primitive_shear {K s w X Y U V : ℝ} (hk : 0 < K)
    (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hw : 0 ≤ w) (hw' : w ≤ 1/2)
    (hg : GenuineAngles X Y) (hg' : GenuineAngles U V)
    (hf : FirstAtOne (rowForm 1 s K) X Y) (hf' : FirstAtOne (rowForm 1 w K) U V)
    (he : ∀ t, 0 < t → coordWeight (rowForm 1 s K) X Y t = coordWeight (rowForm 1 w K) U V t) :
    s = w := by
  rcases le_or_gt K (1/3) with h | h
  · exact primitive_shear_small (smallPrimitive_of_first hk h hs hs' hg hf)
      (smallPrimitive_of_first hk h hw hw' hg' hf') he
  · apply primitive_shear_large (k := √K) (by simpa [sq_sqrt hk.le] using h)
      hs hs' hw hw' (genuine_row_visible hg) (genuine_row_visible hg')
    ext t
    simp only [support_primitive hk]
    exact and_congr_right fun ht => by rw [he t ht]

theorem double_height_bound {K z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/4) (hh : 1 < 4*K+z^2) :
    15/64 < K := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hz') (show 0 ≤ 1/4+z by linarith)]

/-- The exceptional double row has no off-axis mass at 13/4. -/
private theorem exceptional_gap (Y : ℝ) : offMass (1/2) (1/4) (39/16) π Y (13/4) = 0 := by
  by_contra hn
  obtain ⟨i,j,hj,he,_⟩ := (offMass_nonzero (by norm_num) (by norm_num)).mp hn
  change (1/2*(i:ℝ)+1/4*j)^2+39/16*j^2 = 13/4 at he
  have hj1 : j = 1 := by
    by_contra hh
    nlinarith [two_le_sq_of_two_le (show 2 ≤ j by omega),sq_nonneg (1/2*(i:ℝ)+1/4*j)]
  subst j
  norm_num at he
  have hi : i^2+i = 3 := by exact_mod_cast (show (i:ℝ)^2+i = 3 by nlinarith)
  have h₁ : -3 ≤ i := by nlinarith [sq_nonneg (i+2)]
  have h₂ : i ≤ 2 := by nlinarith [sq_nonneg (i-1)]
  interval_cases i <;> norm_num at hi

theorem paired_double_impossible {K z Y C X : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/4)
    (hh : 1 < 4*K+z^2) (hy : sin Y ≠ 0) (hc : 1/4 ≤ C) (hc' : C ≤ 3) (hx : sin X ≠ 0)
    (hk : K = C-C^2/4)
    (he : ∀ t, 0 < t → coordWeight (rowForm (1/2) z (4*K)) π Y t = coordWeight (pairedForm C) π X t) :
    False := by
  have hK := double_height_bound hz hz' hh
  let S := doubleStrip (by linarith : 0 < K) hz hz' hh hy
  obtain ⟨hC,hm⟩ := S.compare_paired hc hc' hx hk he
  change z^2+4*K = min (4*C) (1+2*C) at hm
  have hC' : 1/4 < C := by
    rcases eq_or_lt_of_le hc with h | h
    · rw [← h] at hk; linarith
    · exact h
  have hlt : z^2+4*K < 4*C := by
    nlinarith [mul_pos (show 0 < C-z by linarith) (show 0 < C+z by linarith)]
  have hd : 1+2*C < 4*C := by
    by_contra! h; rw [min_eq_left h] at hm; linarith
  rw [min_eq_right hd.le] at hm
  have h₁ : 1 ≤ 1+2*C := by linarith
  have hw := S.residual_eq (X := X) (by linarith : 0 < C) (by linarith : C < 4) he h₁ (by linarith)
  rw [pairedOff_low hc hC (le_min hd.le le_rfl),if_neg hd.ne',if_pos rfl] at hw
  have hstrip := S.minimum_weight
  change offMass (1/2) z (4*K) π Y (z^2+4*K) = _ at hstrip
  change _ = offMass (1/2) z (4*K) π Y (1+2*C) at hw
  rw [hm,← hw] at hstrip
  have hz₁ : z = 1/4 := by
    by_contra hn
    change _ = 2*(1+cos Y) + (if 2*z=1/2 then _ else _) at hstrip
    rw [if_neg (by intro h; apply hn; linarith : ¬2*z=1/2)] at hstrip
    exact hy (sin_eq_zero_iff_cos_eq.mpr (Or.inl (by linarith)))
  have hfactor : (C-3/4)*(C-5/4) = 0 := by rw [hz₁] at hm; nlinarith
  obtain h | h := mul_eq_zero.mp hfactor
  · have hC₀ : C = 3/4 := by linarith
    have hsp := paired_special (by linarith : 0<C) (by linarith : C<4) hx
    rw [S.residual_eq (by linarith) (by linarith) he (by linarith) (by linarith)] at hsp
    change offMass (1/2) z (4*K) π Y (4-C) ≠ 0 at hsp
    rw [hz₁,show 4*K=39/16 by rw [hk,hC₀]; norm_num,show 4-C=13/4 by linarith] at hsp
    exact hsp (exceptional_gap Y)
  · linarith

#print axioms primitive_shear
#print axioms paired_double_impossible
end
end XrayMath.Pdf
