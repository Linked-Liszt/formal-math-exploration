import XrayMath.Pdf.NormalFrames
import XrayMath.Pdf.PairedShells

namespace XrayMath.Pdf
open Real
open scoped RealInnerProductSpace
noncomputable section

/-- Orient the complementary unit so the sum is extinct, then take that sum as
horizontal generator. All norm and phase identities refer to actual vectors. -/
theorem paired_frame_of_mate {b : Cell} {v : Plane} {R K s X Y : ℝ}
    (F : ShellFrame b v R (rowForm 1 s K) X Y) (hR : 0 < R)
    {i : ℤ} (hi : rowForm 1 s K (i,1) = 1) (hc : cos (i*X+Y) = -cos X) :
    ∃ C, 0 < C ∧ C < 4 ∧ normalizedAreaSq b R = C-C^2/4 ∧
      Nonempty (ShellFrame b v R (pairedForm C) π X) := by
  let p := F.basis 0
  let q := site F.basis (i,1)
  have hp : ‖p‖^2 = R := by simpa [site,rowForm,p] using F.norm (1,0)
  have hq : ‖q‖^2 = R := by simpa [q,hi] using F.norm (i,1)
  have hg : Generates (reciprocal b) p q := by
    have hh := (basis_generates F.basis).reduce_right (-i)
    intro x; rw [← F.lat]; simpa [p,q,site,sub_eq_add_neg,add_comm] using hh x
  have ha : (angle q v : Angle) = ((i*X+Y : ℝ) : Angle) := by
    simp only [q,angle_site,Int.cast_one,one_mul,Angle.coe_add,← zsmul_eq_mul,Angle.coe_zsmul,
      F.phase₀,F.phase₁]
  have hc' := Angle.cos_eq_iff_coe_eq_or_eq_neg.mp (hc.trans (cos_pi_sub X).symm)
  have hor : ∃ u, Generates (reciprocal b) p u ∧ ‖u‖^2 = R ∧ (angle (p+u) v : Angle) = π := by
    rcases hc' with h | h
    · refine ⟨q,hg,hq,?_⟩
      rw [angle_pair_sum,Angle.coe_add,ha,h,Angle.coe_sub,show (angle p v : Angle) = X from F.phase₀]
      abel
    · refine ⟨-q,hg.neg_right,by simpa using hq,?_⟩
      rw [angle_pair_sum,Angle.coe_add,show angle (-q) v = -angle q v by simp [angle],
        Angle.coe_neg,ha,h,neg_neg,Angle.coe_sub,show (angle p v : Angle) = X from F.phase₀]
      abel
  obtain ⟨u,hgu,hu,ha⟩ := hor
  have hr : Generates (reciprocal b) (p+u) p := by
    simpa [sub_eq_add_neg,add_comm] using (hgu.reduce_right (-1)).swap
  obtain ⟨e,h₀,h₁,hl⟩ := generates_cell hr
  let C := ‖e 0‖^2/R
  have hC : 0 < C := div_pos (sq_pos_of_pos (norm_pos_iff.mpr (e.ne_zero 0))) hR
  have hRC : R*C = ‖e 0‖^2 := by dsimp [C]; field_simp
  have hdot : ⟪e 0,e 1⟫ = R*C/2 := by
    rw [hRC,h₀,h₁,inner_add_left,real_inner_self_eq_norm_sq,norm_add_sq_real,
      real_inner_comm u p,hp,hu]; ring
  have hnorm : ‖e 1‖^2 = R := h₁ ▸ hp
  have harea := cellArea_sq e
  rw [cellArea_of_lattice_eq hl,← hRC,hnorm,hdot] at harea
  have hk : normalizedAreaSq b R = C-C^2/4 := by
    unfold normalizedAreaSq
    field_simp [hR.ne']
    linear_combination 4*harea
  have hk0 := normalizedAreaSq_pos b hR
  have hC' : C < 4 := by
    by_contra! hh
    nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hh)] 
  refine ⟨C,hC,hC',hk,⟨⟨e,hl,?_,h₀ ▸ ha,h₁ ▸ F.phase₀⟩⟩⟩
  intro z
  rw [norm_site]
  simp only [gramForm,← hRC,hdot,hnorm,pairedForm]; ring

theorem paired_bounds {b : Cell} {v : Plane} {R C X : ℝ}
    (F : ShellFrame b v R (pairedForm C) π X) (hC : 0 < C) (hC' : C < 4)
    (hm : IsLeast {t | 0 < t ∧ weight b v t ≠ 0} R) (hx : sin X ≠ 0) :
    1/4 ≤ C ∧ C ≤ 3 := by
  have h₀ := F.first hm (2,0)
  norm_num [pairedForm,pairMass,cos_two_pi] at h₀
  have h₂ := F.first hm (-1,2)
  have hvis : pairMass π X (-1,2) ≠ 0 := by
    have h : cos (2*X) ≠ 1 := by rw [cos_two_mul]; intro he; apply hx; nlinarith [sin_sq_add_cos_sq X]
    norm_num [pairMass,show -π+2*X=2*X-π by ring,cos_sub_pi]
    exact fun he => h (by linarith)
  have hq : pairedForm C (-1,2) = 4-C := by unfold pairedForm; push_cast; ring
  rw [hq] at h₂
  have h₂' := h₂ (by linarith) hvis
  constructor <;> linarith [h₀ hC]

/-- At unit weight four the two known unit pairs exhaust the shell, excluding
both endpoints. The weaker bounds are needed when a pure competitor has a tie. -/
theorem paired_strict_bounds {b : Cell} {v : Plane} {R C X : ℝ}
    (F : ShellFrame b v R (pairedForm C) π X) (hC : 0 < C) (hC' : C < 4)
    (hm : IsLeast {t | 0 < t ∧ weight b v t ≠ 0} R) (hx : sin X ≠ 0)
    (hw : weight b v R = 4) : 1/4 < C ∧ C < 3 := by
  obtain ⟨hl,hr⟩ := paired_bounds F hC hC' hm hx
  have he := F.weights hm.1.1 one_pos
  rw [mul_one,hw,paired_split hC hC',if_pos rfl] at he
  have hz : pairedOff C X 1 = 0 := by linarith
  constructor
  · apply lt_of_le_of_ne hl
    rintro rfl
    have hh : pairedOff (1/4) X (min (4*(1/4)) (1+2*(1/4))) ≠ 0 :=
      (pairedOff_least (le_refl (1/4)) (by norm_num)
        (fun h => hx (sin_eq_zero_iff_cos_eq.mpr (Or.inl h)))).1
    norm_num at hh; exact hh hz
  · apply lt_of_le_of_ne hr
    rintro rfl
    have hh := paired_special hC hC' hx
    norm_num at hh; exact hh hz

#print axioms paired_strict_bounds
#print axioms paired_frame_of_mate
#print axioms paired_bounds
end
end XrayMath.Pdf
