import XrayMath.Pdf.ShapeAssembly
import XrayMath.Pdf.IndexTwo
import XrayMath.Pdf.Rigidity

namespace XrayMath.Pdf
open Real
open scoped Classical
noncomputable section

private theorem pure_frame {c : Cell} {R K : ℝ}
    (hm : IsLeast {t | 0<t ∧ weight c 0 t ≠ 0} R) (hK : normalizedAreaSq c R = 4*K) :
    ∃ s, Nonempty (ShellFrame c 0 R (rowForm 1 s (4*K)) 0 0) ∧
      0 ≤ s ∧ s ≤ 1/2 ∧ 1 ≤ 4*K+s^2 := by
  have h := first_shell_frames c 0 hm
  rw [hK] at h
  rcases h with ⟨s,X,Y,⟨F⟩,hs,hs',_⟩ | ⟨s,Y,⟨F⟩,_,_,_⟩
  · let G : ShellFrame c 0 R (rowForm 1 s (4*K)) 0 0 :=
      ⟨F.basis,F.lat,F.norm,by simp [angle],by simp [angle]⟩
    have hpos := normalizedAreaSq_pos c hm.1.1
    rw [hK] at hpos
    have hh := G.first hm (0,1)
    norm_num [pairMass,rowForm] at hh
    exact ⟨s,⟨G⟩,hs,hs',by linarith [hh (by nlinarith [sq_nonneg s])]⟩
  · have hh := congrArg Angle.cos F.phase₀
    norm_num [angle] at hh

private theorem pure_fourfold {s K : ℝ} (hk : 0 < K) (t : ℝ) :
    ∃ n : ℕ, coordWeight (rowForm 1 s (4*K)) 0 0 t = 4*n := by
  let hf := finiteLevel_row (s := s) one_pos (show 0 < 4*K by positivity) t
  let S := hf.toFinset.filter Upper
  refine ⟨S.card,?_⟩
  rw [coordWeight_eval S (fun z hu he _ => Finset.mem_filter.mpr ⟨hf.mem_toFinset.mpr he,hu⟩)]
  calc
    _ = ∑ _z ∈ S, (4:ℝ) := Finset.sum_congr rfl (fun z hz => by
      obtain ⟨hm,hu⟩ := Finset.mem_filter.mp hz
      have hq : rowForm 1 s (4*K) z = t := hf.mem_toFinset.mp hm
      norm_num [shellTerm,hu,hq,pairMass])
    _ = _ := by simp [mul_comm]

private theorem small_pure_mate {K s X Y u : ℝ} (hk : 0 < K) (P : SmallPrimitive K s X Y)
    (he : coordWeight (rowForm 1 s K) X Y 1 = coordWeight (rowForm 1 u (4*K)) 0 0 1) :
    rowForm 1 s K (-1,1) = 1 ∧ cos ((-1:ℤ)*X+Y) = -cos X := by
  obtain ⟨n,hn⟩ := pure_fourfold (s := u) hk 1
  rw [P.weight (by linarith),hn] at he
  have hr := P.partialWeight
  have hE : K+(1-s)^2=1 := by
    by_contra h
    simp [h] at he
    split_ifs at he
    · have : (1:ℝ) < n ∧ (n:ℝ) < 2 := by constructor <;> linarith [hr.1,hr.2]
      exact_mod_cast (show ¬ (1 < n ∧ n < 2) by omega) (by exact_mod_cast this)
    · have : (0:ℝ) < n ∧ (n:ℝ) < 1 := by constructor <;> linarith [hr.1,hr.2]
      exact (show ¬ (0 < n ∧ n < 1) by omega) (by exact_mod_cast this)
  have hy := sin_eq_zero_iff_cos_eq.mpr (Or.inr P.extinct)
  exact ⟨by norm_num [rowForm]; nlinarith,by simp [cos_add,P.extinct,hy]⟩

private theorem double_pure {K z Y s : ℝ} (hk : 0 < K) (hz : 0 ≤ z) (hz' : z ≤ 1/4)
    (hh : 1 < 4*K+z^2) (hy : sin Y ≠ 0) (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hm : 1 ≤ 4*K+s^2)
    (he : ∀ t, 0<t → coordWeight (rowForm 1 s (4*K)) 0 0 t =
      coordWeight (rowForm (1/2) z (4*K)) π Y t) : False := by
  let D := doubleStrip hk hz hz' hh hy
  let P := pureStrip hk hs hs' hm
  have heq {t : ℝ} (ht : 0 < t) : offMass 1 s (4*K) 0 0 t = offMass (1/2) z (4*K) π Y t :=
    add_left_cancel ((P.spectrum t ht).symm.trans ((he t ht).trans (D.spectrum t ht)))
  have hsz : s = z := P.shear_eq D he
  subst s
  have h := heq (t := z^2+4*K) (by positivity)
  have hWd := D.minimum_weight
  have hWp := P.minimum_weight
  change offMass (1/2) z (4*K) π Y (z^2+4*K) = 2*(1+cos Y)+(if 2*z=1/2 then _ else _) at hWd
  change offMass 1 z (4*K) 0 0 (z^2+4*K) = 2*(1+cos 0)+(if 2*z=1 then _ else _) at hWp
  rw [hWp,hWd,if_neg (by linarith : ¬2*z=1)] at h
  by_cases he' : 2*z=1/2
  · have hz₀ : z=1/4 := by linarith
    subst z; exact double_index_two_exclusion hk hy he
  · rw [if_neg he'] at h
    norm_num at h
    exact hy (sin_eq_zero_iff_cos_eq.mpr (Or.inl (by linarith)))

theorem bravaisReciprocalExclusion_proved : BravaisReciprocalExclusion := by
  intro b c v hv ha he
  obtain ⟨R,hm⟩ := exists_first_visible b v
  have hR := hm.1.1
  let K := normalizedAreaSq b R
  have hk : 0 < K := normalizedAreaSq_pos _ hR
  have hratio : cellArea (reciprocal c) = 2*cellArea (reciprocal b) := by
    apply mul_right_cancel₀ (cellArea_pos c).ne'
    calc _ = 1 := reciprocal_area c
         _ = _ := by rw [← reciprocal_area b,ha]; ring
  have hK : normalizedAreaSq c R = 4*K := by simp only [K,normalizedAreaSq,hratio]; ring
  have hmc : IsLeast {t | 0<t ∧ weight c 0 t ≠ 0} R := by simpa only [he] using hm
  obtain ⟨s,⟨G⟩,hs,hs',hmin⟩ := pure_frame hmc hK
  let S := pureStrip hk hs hs' hmin
  rcases first_shell_frames b v hm with ⟨z,X,Y,⟨P⟩,hz,hz',hX⟩ | ⟨z,Y,⟨D⟩,hz,hz',hd⟩
  · have eqW (t : ℝ) (ht : 0 < t) := (frame_weights_eq P G hR he ht).symm
    obtain ⟨C,hC,hC',hA,hV,⟨T⟩⟩ : ∃ C, 1/4 ≤ C ∧ C ≤ 3 ∧ K=C-C^2/4 ∧ sin X ≠ 0 ∧
        Nonempty (ShellFrame b v R (pairedForm C) π X) := by
      rcases le_or_gt K (1/4) with h | h
      · have pp := smallPrimitive_of_first hk (by linarith : K ≤ 1/3) hz hz' (P.genuine hv) (P.first hm)
        obtain ⟨hi,hc⟩ := small_pure_mate hk pp (eqW 1 one_pos).symm
        obtain ⟨C,hC,hC',hA,⟨T⟩⟩ := paired_frame_of_mate P hR hi hc
        have hV := mt sin_eq_zero_iff_cos_eq.mp (not_or.mpr ⟨pp.partialWeight.2.ne,pp.partialWeight.1.ne'⟩)
        obtain ⟨h₁,h₂⟩ := paired_bounds T hC hC' hm hV
        exact ⟨C,h₁,h₂,hA,hV,⟨T⟩⟩
      · exact paired_against_strip P S hm (P.genuine hv) hz hz' hX (by linarith)
          (S.unit (by change 1<s^2+4*K; nlinarith [sq_nonneg s])) eqW
    have eqT (t : ℝ) (ht : 0 < t) := (frame_weights_eq T G hR he ht).symm
    obtain ⟨hlt,hσ⟩ := S.compare_paired hC hC' hV hA eqT
    change s^2+4*K = min (4*C) (1+2*C) at hσ
    have hshape : s=C ∨ s=1-C := by
      rcases le_total (4*C) (1+2*C) with h | h
      · rw [min_eq_left h] at hσ
        exact Or.inl ((sq_eq_sq₀ hs (by linarith)).mp (by linarith))
      · rw [min_eq_right h] at hσ
        exact Or.inr ((sq_eq_sq₀ hs (by linarith)).mp (by nlinarith))
    exact paired_index_two_exclusion hk (by linarith) hlt hA hshape hV eqT
  · have hY : sin Y ≠ 0 := (D.genuine hv).resolve_left (by simp)
    exact double_pure hk hz hz' (hd hY) hY hs hs' hmin (fun _ ht => (frame_weights_eq D G hR he ht).symm)

/-- The closing one-site observation of Lemma 10, with ordinary direct shell cardinalities. -/
theorem bravais_shell_rigidity (b c : Cell)
    (h : ∀ t : ℝ, 0 ≤ t → Nat.card (shell b 0 t) = Nat.card (shell c 0 t)) :
    ∃ f : Plane ≃ᵢ Plane, f '' (lattice b : Set Plane) = (lattice c : Set Plane) := by
  obtain ⟨ha,he⟩ := area_weight_of_counts b c 0 0 (fun t ht => by simp only [count,h t ht])
  obtain ⟨R,hm⟩ := exists_first_visible b 0
  have hn : IsLeast {t | 0<t ∧ weight c 0 t ≠ 0} R := by simpa only [he] using hm
  let K := normalizedAreaSq b R/4
  have hK : normalizedAreaSq b R = 4*K := by dsimp [K];ring
  have hk : 0 < K := div_pos (normalizedAreaSq_pos b hm.1.1) (by norm_num)
  obtain ⟨s,⟨F⟩,hs,hs',hf⟩ := pure_frame hm hK
  obtain ⟨z,⟨G⟩,hz,hz',hg⟩ := pure_frame hn ((normalizedAreaSq_eq ha).symm.trans hK)
  have hsz : s = z := (pureStrip hk hs hs' hf).shear_eq (pureStrip hk hz hz' hg)
    (fun t ht => frame_weights_eq F G hm.1.1 he ht)
  subst z
  obtain ⟨L,hL⟩ := match_of_frames F G
  have hc : MatchingCharacters b c 0 0 := ⟨L,hL,fun _ _ => ⟨0,by simp⟩⟩
  simpa [pattern] using pattern_isometry_of_match hc

#print axioms bravais_shell_rigidity
#print axioms bravaisReciprocalExclusion_proved
end
end XrayMath.Pdf
