import XrayMath.Pdf.PairedShells
import XrayMath.Pdf.StripShells

namespace XrayMath.Pdf
open Real
open scoped Classical
noncomputable section

/-- Both comparison lattices have the same horizontal spectrum. Their first
off-axis index is z²+4K, with K the squared normalized two-site area. -/
structure StripView (K : ℝ) (W : ℝ → ℝ) where
  a : ℝ
  z : ℝ
  X : ℝ
  Y : ℝ
  positive : 0 < a
  nonneg : 0 ≤ z
  reduced : z ≤ a/2
  height_pos : 0 < K
  minimal : 1 ≤ z^2+4*K
  row_gap : z^2+4*K < 4*(4*K)
  visible : cos Y ≠ -1
  spectrum : ∀ t, 0 < t → W t = axisMass t + offMass a z (4*K) X Y t

namespace StripView
variable {K : ℝ} {W : ℝ → ℝ} (S : StripView K W)

include S
theorem least : IsLeast {t | offMass S.a S.z (4*K) S.X S.Y t ≠ 0} (S.z^2+4*K) :=
  offMass_least S.positive S.nonneg S.reduced (by linarith [S.height_pos]) S.row_gap S.visible

theorem minimum_weight :
    offMass S.a S.z (4*K) S.X S.Y (S.z^2+4*K) = 2*(1+cos S.Y) +
      (if 2*S.z=S.a then 2*(1+cos (S.Y-S.X)) else 0) :=
  offMass_at_min S.positive S.nonneg S.reduced (by linarith [S.height_pos]) S.row_gap

theorem below {t : ℝ} (ht : 0 < t) (hm : t < S.z^2+4*K) : W t = axisMass t := by
  rw [S.spectrum t ht]
  have hz : offMass S.a S.z (4*K) S.X S.Y t = 0 := by
    by_contra h; exact hm.not_ge (S.least.2 h)
  rw [hz,add_zero]

theorem unit (h : 1 < S.z^2+4*K) : W 1 = 4 := (S.below one_pos h).trans axisMass_one

theorem residual_eq {C X t : ℝ} (hc : 0 < C) (hc' : C < 4)
    (he : ∀ t, 0 < t → W t = coordWeight (pairedForm C) π X t) (h₁ : 1 ≤ t) (h₄ : t < 4) :
    pairedOff C X t = offMass S.a S.z (4*K) S.X S.Y t := by
  have hh := (S.spectrum t (by linarith)).symm.trans (he t (by linarith))
  rw [paired_split hc hc'] at hh
  rcases eq_or_lt_of_le h₁ with h | h
  · subst t; simp [axisMass_one] at hh; linarith
  · simp [h.ne',axisMass_between h h₄] at hh; exact hh.symm

/-- The remaining paired-unit shapes have C < 1 and their residual minimum
equals the comparison minimum, including a tie at the unit shell. -/
theorem compare_paired {C X : ℝ} (hc : 1/4 ≤ C) (hc' : C ≤ 3)
    (hx : sin X ≠ 0) (hk : K = C-C^2/4)
    (he : ∀ t, 0 < t → W t = coordWeight (pairedForm C) π X t) :
    C < 1 ∧ S.z^2+4*K = min (4*C) (1+2*C) := by
  have hC : 0 < C := by linarith
  have hC' : C < 4 := by linarith
  have hz := sq_nonneg S.z
  have hlt : C < 1 := by
    by_contra! hh
    rcases eq_or_lt_of_le hh with h | h
    · subst C
      have hK : K = 3/4 := by linarith
      have hW : 4 < W 3 := he 3 (by norm_num) ▸ paired_at_three hx
      by_cases h : S.z = 0
      · have hm : S.z^2+4*K = 3 := by rw [h,hK]; norm_num
        have hw := S.minimum_weight
        rw [hm,if_neg (by linarith [S.positive] : ¬ 2*S.z = S.a)] at hw
        rw [S.spectrum 3 (by norm_num),axisMass_between (by norm_num) (by norm_num),hw] at hW
        linarith [cos_le_one S.Y]
      · rw [S.below (by norm_num) (by nlinarith [sq_pos_of_ne_zero h]),axisMass_between (by norm_num) (by norm_num)] at hW
        norm_num at hW
    · have ht : 1 ≤ 4-C := by linarith
      have hm : 4-C < S.z^2+4*K := by nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hC')]
      have hw := paired_special hC hC' hx
      rw [S.residual_eq hC hC' he ht (by linarith)] at hw
      exact hm.not_ge (S.least.2 hw)
  have hmin := pairedOff_least hc hlt (fun h => hx (sin_eq_zero_iff_cos_eq.mpr (Or.inl h)))
  let d := min (4*C) (1+2*C)
  have hd₁ : 1 ≤ d := le_min (by linarith) (by linarith)
  have hd₄ : d < 4 := (min_le_right ..).trans_lt (by linarith)
  have hd : pairedOff C X d ≠ 0 := hmin.1
  rw [S.residual_eq hC hC' he hd₁ hd₄] at hd
  have hm := S.least.2 hd
  have hz' : offMass S.a S.z (4*K) S.X S.Y (S.z^2+4*K) ≠ 0 := S.least.1
  rw [← S.residual_eq hC hC' he S.minimal (hm.trans_lt hd₄)] at hz'
  exact ⟨hlt,le_antisymm hm (hmin.2 hz')⟩

theorem shear_eq {W' : ℝ → ℝ} (T : StripView K W') (he : ∀ t, 0 < t → W t = W' t) : S.z = T.z := by
  have bound {P Q : ℝ → ℝ} (U : StripView K P) (V : StripView K Q)
      (h : ∀ t, 0 < t → P t = Q t) : U.z^2+4*K ≤ V.z^2+4*K := by
    have ht : 0 < V.z^2+4*K := by linarith [V.minimal]
    have hd := h _ ht
    rw [U.spectrum _ ht,V.spectrum _ ht,add_right_inj] at hd
    apply U.least.2
    change offMass U.a U.z (4*K) U.X U.Y _ ≠ 0
    rw [hd]; exact V.least.1
  exact (sq_eq_sq₀ S.nonneg T.nonneg).mp (by linarith [bound S T he,bound T S (fun t ht => (he t ht).symm)])

/-- A full horizontal primitive pair cannot agree with a strip whose first
off-axis index is beyond the primitive row-one witness. -/
theorem exclude_full {s X Y : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hk : 15/64 < K)
    (hg : GenuineAngles X Y) (hX : cos X = 1)
    (he : ∀ t, 0 < t → W t = coordWeight (rowForm 1 s K) X Y t) : False := by
  have hA : (X : Angle) = 0 := by
    have hh := Angle.cos_eq_iff_coe_eq_or_eq_neg.mp (hX.trans cos_zero.symm)
    simpa using hh
  have hy := hg.resolve_left (not_not_intro (sin_eq_zero_iff_cos_eq.mpr (Or.inl hX)))
  have hY : cos Y ≠ -1 := fun h => hy (sin_eq_zero_iff_cos_eq.mpr (Or.inr h))
  have hK := S.height_pos
  have ht : 0 < s^2+K := by positivity
  have hm : s^2+K < S.z^2+4*K := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤ 1/2+s by linarith),sq_nonneg S.z]
  have hh := (S.below ht hm).symm.trans (he _ ht)
  rw [strip_decomposition one_pos hK (Or.inl ⟨rfl,hA⟩)] at hh
  have hw := (offMass_nonzero (a := 1) (s := s) (X := X) (Y := Y) (t := s^2+K) one_pos hK).mpr
    ⟨0,1,by decide,by simp [rowForm],by simp [pairMass]; intro h; exact hY (by linarith)⟩
  exact hw (by linarith)

end StripView

/-- D has a strict minimum above 1 and an intrinsically non-real row phase. -/
def doubleStrip {K z Y : ℝ} (hk : 0 < K) (hz : 0 ≤ z) (hz' : z ≤ 1/4)
    (hh : 1 < 4*K+z^2) (hy : sin Y ≠ 0) :
    StripView K (coordWeight (rowForm (1/2) z (4*K)) π Y) where
  a := 1/2
  z := z
  X := π
  Y := Y
  positive := by norm_num
  nonneg := hz
  reduced := by linarith
  height_pos := hk
  minimal := by linarith
  row_gap := by nlinarith [mul_nonneg (sub_nonneg.mpr hz') (show 0 ≤ 1/4+z by linarith)]
  visible := fun h => hy (sin_eq_zero_iff_cos_eq.mpr (Or.inr h))
  spectrum t _ := strip_decomposition (by norm_num) (by positivity) (Or.inr ⟨rfl,rfl⟩) t

def pureStrip {K s : ℝ} (hk : 0 < K) (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hm : 1 ≤ 4*K+s^2) :
    StripView K (coordWeight (rowForm 1 s (4*K)) 0 0) where
  a := 1
  z := s
  X := 0
  Y := 0
  positive := one_pos
  nonneg := hs
  reduced := hs'
  height_pos := hk
  minimal := by linarith
  row_gap := by nlinarith [mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤ 1/2+s by linarith)]
  visible := by norm_num
  spectrum t _ := strip_decomposition one_pos (by positivity) (Or.inl ⟨rfl,rfl⟩) t

#print axioms StripView.compare_paired
#print axioms StripView.exclude_full
end
end XrayMath.Pdf
