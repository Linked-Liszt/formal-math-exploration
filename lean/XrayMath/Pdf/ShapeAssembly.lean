import XrayMath.Pdf.ShapeComparison
import XrayMath.Pdf.PairedFrame
import XrayMath.Pdf.UnitShell

namespace XrayMath.Pdf
open Real
open scoped RealInnerProductSpace
noncomputable section

theorem paired_against_strip {b : Cell} {v : Plane} {R K s X Y : ℝ} {W : ℝ → ℝ}
    (P : ShellFrame b v R (rowForm 1 s K) X Y) (S : StripView K W)
    (hm : IsLeast {t | 0<t ∧ weight b v t ≠ 0} R) (hg : GenuineAngles X Y)
    (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hv : cos X ≠ -1) (hk : 15/64 < K)
    (hunit : W 1 = 4) (he : ∀ t, 0 < t → W t = coordWeight (rowForm 1 s K) X Y t) :
    ∃ C, 1/4 ≤ C ∧ C ≤ 3 ∧ normalizedAreaSq b R = C-C^2/4 ∧ sin X ≠ 0 ∧
      Nonempty (ShellFrame b v R (pairedForm C) π X) := by
  have hX := fun h => S.exclude_full hs hs' hk hg h he
  have hx := mt sin_eq_zero_iff_cos_eq.mp (not_or.mpr ⟨hX,hv⟩)
  obtain ⟨i,hi,hc⟩ := primitive_unit_mate hk hs hs' (P.first hm)
    ⟨lt_of_le_of_ne (neg_one_le_cos _) hv.symm,lt_of_le_of_ne (cos_le_one _) hX⟩ ((he 1 one_pos).symm.trans hunit)
  obtain ⟨C,hC,hC',hA,⟨T⟩⟩ := paired_frame_of_mate P hm.1.1 hi hc
  obtain ⟨h₁,h₂⟩ := paired_bounds T hC hC' hm hx
  exact ⟨C,h₁,h₂,hA,hx,⟨T⟩⟩

private theorem no_primitive_double {b c : Cell} {v w : Plane} {R K s X Y z V : ℝ}
    (P : ShellFrame b v R (rowForm 1 s K) X Y) (D : ShellFrame c w R (rowForm (1/2) z (4*K)) π V)
    (hm : IsLeast {t | 0<t ∧ weight b v t ≠ 0} R) (hg : GenuineAngles X Y)
    (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hv : cos X ≠ -1) (hz : 0 ≤ z) (hz' : z ≤ 1/4)
    (hh : 1 < 4*K+z^2) (hV : sin V ≠ 0) (hk : K = normalizedAreaSq b R)
    (he : ∀ t, weight b v t = weight c w t) : False := by
  have hK := double_height_bound hz hz' hh
  let S := doubleStrip (by linarith : 0 < K) hz hz' hh hV
  have hunit := S.unit (by change 1 < z^2+4*K; linarith)
  obtain ⟨C,h₁,h₂,hA,hX,⟨T⟩⟩ := paired_against_strip P S hm hg hs hs' hv hK hunit
    (fun _ h => (frame_weights_eq P D hm.1.1 he h).symm)
  exact paired_double_impossible hz hz' hh hV h₁ h₂ hX (hk.trans hA)
    (fun _ h => (frame_weights_eq T D hm.1.1 he h).symm)

theorem match_first_shapes (b c : Cell) (v w : Plane)
    (hv : (2:ℤ) • v ∉ lattice b) (hw : (2:ℤ) • w ∉ lattice c)
    (ha : cellArea b = cellArea c) (he : ∀ t, weight b v t = weight c w t) : LatticeMatch b c := by
  obtain ⟨R,hm⟩ := exists_first_visible b v
  have hn : IsLeast {t | 0<t ∧ weight c w t ≠ 0} R := by simpa only [he] using hm
  let K := normalizedAreaSq b R
  have hk := normalizedAreaSq_pos b hm.1.1
  have h := first_shell_frames c w hn
  rw [← normalizedAreaSq_eq ha] at h
  rcases first_shell_frames b v hm with ⟨s,X,Y,⟨F⟩,hs,hs',hX⟩ | ⟨s,Y,⟨F⟩,hs,hs',hmin⟩
  · rcases h with ⟨z,U,V,⟨G⟩,hz,hz',hU⟩ | ⟨z,V,⟨G⟩,hz,hz',hmin⟩
    · have hh := primitive_shear hk hs hs' hz hz' (F.genuine hv) (G.genuine hw)
        (F.first hm) (G.first hn) (fun _ h => frame_weights_eq F G hm.1.1 he h)
      subst z; exact match_of_frames F G
    · have hV : sin V ≠ 0 := (G.genuine hw).resolve_left (by simp)
      exact (no_primitive_double F G hm (F.genuine hv) hs hs' hX hz hz' (hmin hV) hV rfl he).elim
  · have hY : sin Y ≠ 0 := (F.genuine hv).resolve_left (by simp)
    rcases h with ⟨z,U,V,⟨G⟩,hz,hz',hU⟩ | ⟨z,V,⟨G⟩,hz,hz',hmin'⟩
    · exact (no_primitive_double G F hn (G.genuine hw) hz hz' hU hs hs' (hmin hY) hY
        (normalizedAreaSq_eq ha) (fun _ => (he _).symm)).elim
    · have hV : sin V ≠ 0 := (G.genuine hw).resolve_left (by simp)
      let S := doubleStrip hk hs hs' (hmin hY) hY
      let T := doubleStrip hk hz hz' (hmin' hV) hV
      have hh : s = z := S.shear_eq T (fun _ h => frame_weights_eq F G hm.1.1 he h)
      subst z; exact match_of_frames F G

#print axioms match_first_shapes
end
end XrayMath.Pdf
