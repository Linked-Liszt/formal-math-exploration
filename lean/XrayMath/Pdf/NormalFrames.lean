import XrayMath.Pdf.FrameGeometry
import XrayMath.Pdf.FirstShell

namespace XrayMath.Pdf
open Real
open scoped RealInnerProductSpace
noncomputable section

namespace ShellFrame
variable {b : Cell} {v : Plane} {R X Y : ℝ} {Q : Index₂ → ℝ}
variable (F : ShellFrame b v R Q X Y)
include F
theorem first (hm : IsLeast {t | 0 < t ∧ weight b v t ≠ 0} R) : FirstAtOne Q X Y := by
  intro z hz hvis
  have h₀ := hm.1.1
  have hq := F.norm z
  have he : pairMass (angle (F.basis 0) v) (angle (F.basis 1) v) z = pairMass X Y z :=
    congrFun (pairMass_angle_congr F.phase₀ F.phase₁) z
  have hV : Visible v (site F.basis z) := by
    unfold Visible
    contrapose! hvis
    rw [← he]
    unfold pairMass angle
    rw [show (z.1:ℝ)*(2*π*⟪F.basis 0,v⟫)+z.2*(2*π*⟪F.basis 1,v⟫) =
      2*π*⟪site F.basis z,v⟫ by
        simp only [site,← Int.cast_smul_eq_zsmul ℝ,inner_add_left,real_inner_smul_left];ring,hvis,mul_zero]
  have hl : site F.basis z ∈ lattice (reciprocal b) :=
    F.lat ▸ (basis_generates _ _).mpr ⟨_,_,rfl⟩
  have h := hm.2 ⟨mul_pos h₀ hz,(weight_ne_zero_iff ..).mpr ⟨_,⟨hl,by simpa using hq⟩,hV⟩⟩
  exact (le_mul_iff_one_le_right h₀).mp h

theorem genuine (hv : (2:ℤ) • v ∉ lattice b) : GenuineAngles X Y := by
  by_contra! hn
  change ¬ (sin X ≠ 0 ∨ sin Y ≠ 0) at hn
  push_neg at hn
  have per (i : Fin 2) : ∃ m : ℤ, (m:ℝ) = 2*⟪F.basis i,v⟫ := by
    have h : sin (angle (F.basis i) v) = 0 := by
      fin_cases i
      · exact (congrArg Angle.sin F.phase₀).trans hn.1
      · exact (congrArg Angle.sin F.phase₁).trans hn.2
    obtain ⟨m,hm⟩ := sin_eq_zero_iff.mp h
    exact ⟨m,mul_right_cancel₀ pi_ne_zero (by unfold angle at hm; linarith)⟩
  apply hv
  apply (mem_lattice_iff_pairings b _).mpr
  intro q hq
  obtain ⟨i,j,rfl⟩ := (basis_generates _ _).mp (F.lat.symm ▸ hq)
  obtain ⟨m,hm⟩ := per 0
  obtain ⟨n,hn⟩ := per 1
  refine ⟨i*m+j*n,?_⟩
  simp only [← Int.cast_smul_eq_zsmul ℝ,Int.cast_ofNat,inner_add_left,
    real_inner_smul_left,real_inner_smul_right,Int.cast_add,Int.cast_mul,hm,hn]
  ring
end ShellFrame

def normalizedAreaSq (b : Cell) (R : ℝ) := (cellArea (reciprocal b)/R)^2

theorem normalizedAreaSq_pos (b : Cell) {R : ℝ} (hR : 0 < R) : 0 < normalizedAreaSq b R :=
  sq_pos_of_pos (div_pos (cellArea_pos _) hR)

theorem normalizedAreaSq_eq {b c : Cell} {R : ℝ} (ha : cellArea b = cellArea c) :
    normalizedAreaSq b R = normalizedAreaSq c R := by
  have hh := reciprocal_area b
  rw [ha] at hh
  rw [normalizedAreaSq,normalizedAreaSq,mul_right_cancel₀ (cellArea_pos c).ne' (hh.trans (reciprocal_area c).symm)]

/-- The completion keeps the specified first generator. -/
theorem row_frame_of_generator {b : Cell} {p q : Plane}
    (hg : Generates (reciprocal b) p q) {R a : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hp : ‖p‖^2 = R*a^2) :
    ∃ (s : ℝ) (e : Cell), e 0 = p ∧ lattice e = lattice (reciprocal b) ∧
      0 ≤ s ∧ s ≤ a/2 ∧
      ∀ z, ‖site e z‖^2 = R*rowForm a s (normalizedAreaSq b R / a^2) z := by
  have hp0 : p ≠ 0 := by intro hz; rw [hz] at hp; simp [hR.ne',ha.ne'] at hp
  obtain ⟨e,he,hl,hpos,hbound⟩ := reduced_completion hg hp0
  let s := ⟪e 0,e 1⟫/(R*a)
  have h₀ : ‖e 0‖^2 = R*a^2 := he ▸ hp
  have hs : s*(R*a) = ⟪e 0,e 1⟫ := div_mul_cancel₀ _ (mul_pos hR ha).ne'
  have hh := cellArea_sq e
  rw [cellArea_of_lattice_eq hl,h₀,← hs] at hh
  have h₁ : ‖e 1‖^2 = R*(s^2+normalizedAreaSq b R/a^2) := by
    unfold normalizedAreaSq
    field_simp [hR.ne',ha.ne']
    linear_combination -hh
  refine ⟨s,e,he,hl,div_nonneg hpos (mul_pos hR ha).le,(div_le_iff₀ (mul_pos hR ha)).mpr ?_,?_⟩
  · rw [h₀] at hbound
    nlinarith
  · intro z
    rw [norm_site]
    simp only [gramForm,h₀,h₁,← hs,rowForm]
    ring

def PrimitiveUnit (b : Cell) (v : Plane) (R : ℝ) : Prop :=
  ∃ p q, Generates (reciprocal b) p q ∧ ‖p‖^2 = R ∧ Visible v p

/-- On the D side every primitive visible direction is strictly above the unit shell. -/
theorem first_shell_frames (b : Cell) (v : Plane) {R : ℝ}
    (hm : IsLeast {t | 0 < t ∧ weight b v t ≠ 0} R) :
    (∃ s X Y, Nonempty (ShellFrame b v R (rowForm 1 s (normalizedAreaSq b R)) X Y) ∧
       0 ≤ s ∧ s ≤ 1/2 ∧ cos X ≠ -1) ∨
    (∃ s Y, Nonempty (ShellFrame b v R (rowForm (1/2) s (4*normalizedAreaSq b R)) π Y) ∧
       0 ≤ s ∧ s ≤ 1/4 ∧ (sin Y ≠ 0 → 1 < 4*normalizedAreaSq b R+s^2)) := by
  have hR := hm.1.1
  by_cases hP : PrimitiveUnit b v R
  · obtain ⟨p,q,hg,hp,hv⟩ := hP
    obtain ⟨s,e,he,hl,hs,hs',hQ⟩ := row_frame_of_generator hg hR (a := 1) one_pos (by simpa)
    refine Or.inl ⟨s,angle (e 0) v,angle (e 1) v,⟨⟨e,hl,by simpa using hQ,rfl,rfl⟩⟩,hs,hs',?_⟩
    rw [he]; exact fun h => hv (by change 1+cos (angle p v) = 0; linarith)
  obtain ⟨x,hx,hv⟩ := (weight_ne_zero_iff ..).mp hm.1.2
  have hxR : ‖x‖^2 = R := by simpa using hx.2
  obtain ⟨p,q,hg,hp | ⟨hp,hext⟩⟩ := first_shell_generators b v x hx.1 (hxR.symm ▸ hm)
  · exact (hP ⟨p,q,hg,hp ▸ hxR,hp ▸ hv⟩).elim
  have hp' : ‖p‖^2 = R*(1/2:ℝ)^2 := by
    rw [hp,← Int.cast_smul_eq_zsmul ℝ] at hxR
    norm_num [norm_smul,mul_pow] at hxR
    linarith
  obtain ⟨s,e,he,hl,hs,hs',hQ⟩ := row_frame_of_generator hg hR (a := 1/2) (by norm_num) hp'
  have hQ' : ∀ z, ‖site e z‖^2 = R * rowForm (1/2) s (4*normalizedAreaSq b R) z := by
    convert hQ using 3 <;> norm_num <;> ring
  let Y := angle (e 1) v
  have hxπ : (angle (e 0) v : Angle) = π := by
    rw [he]; apply angle_pi_of_extinct
    have h : 1+cos (angle p v) = 0 := not_ne_iff.mp hext
    linarith
  let F : ShellFrame b v R (rowForm (1/2) s (4*normalizedAreaSq b R)) π Y := ⟨e,hl,hQ',hxπ,rfl⟩
  refine Or.inr ⟨s,Y,⟨F⟩,hs,by linarith,fun hy => ?_⟩
  have hY : cos Y ≠ -1 := fun h => hy (sin_eq_zero_iff_cos_eq.mpr (Or.inr h))
  have hk := normalizedAreaSq_pos b hR
  have hmin := F.first hm (0,1)
  norm_num [rowForm,pairMass] at hmin
  have hle := hmin (by nlinarith [sq_nonneg s]) (fun h => hY (by linarith))
  apply lt_of_le_of_ne (by linarith)
  intro hh
  apply hP
  have hgen : Generates (reciprocal b) (e 1) (e 0) := by
    intro x; rw [← hl]; exact (basis_generates e).swap x
  refine ⟨e 1,e 0,hgen,?_,fun h => hY (by change 1+cos Y = 0 at h; linarith)⟩
  have h := hQ' (0,1)
  norm_num [site,rowForm] at h
  nlinarith [congrArg (R*·) hh]

#print axioms first_shell_frames
#print axioms ShellFrame.genuine
end
end XrayMath.Pdf
