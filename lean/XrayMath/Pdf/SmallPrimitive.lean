import XrayMath.Pdf.BinaryShells

namespace XrayMath.Pdf
open Real
noncomputable section

structure SmallPrimitive (K s X Y : ℝ) : Prop where
  height_pos : 0 < K
  height_bound : K ≤ 1/3
  shear_nonneg : 0 ≤ s
  shear_bound : s < 1/5
  extinct : cos Y = -1
  partialWeight : -1 < cos X ∧ cos X < 1
  firstDiagonal : 1 ≤ K + (1-s)^2
  firstDouble : 1 ≤ 4*(K+s^2)

theorem smallPrimitive_of_first {K s X Y : ℝ} (hk : 0 < K) (hk' : K ≤ 1/3)
    (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hg : GenuineAngles X Y)
    (hf : FirstAtOne (rowForm 1 s K) X Y) : SmallPrimitive K s X Y := by
  have hs2 : s^2 ≤ 1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs') (by linarith : 0 ≤ 1/2+s)]
  have hb := hf (0,1)
  norm_num [rowForm,pairMass] at hb
  have hc : cos Y = -1 := by
    by_contra h
    have hh := hb (by positivity) (fun he => h (by linarith))
    linarith
  have hy := sin_eq_zero_iff_cos_eq.mpr (Or.inr hc)
  have hx := hg.resolve_right (not_not_intro hy)
  have hxc := mt sin_eq_zero_iff_cos_eq.mpr hx
  have hr : -1 < cos X ∧ cos X < 1 :=
    ⟨lt_of_le_of_ne (neg_one_le_cos _) (fun h => hxc (Or.inr h.symm)),
     lt_of_le_of_ne (cos_le_one _) (fun h => hxc (Or.inl h))⟩
  have hE := hf (-1,1)
  norm_num [rowForm,pairMass,cos_add,hc,hy] at hE
  have he : 1 ≤ K+(1-s)^2 := by
    have := hE (by nlinarith [sq_nonneg (-1+s)]) (by linarith [hr.2])
    nlinarith
  have hF := hf (0,2)
  norm_num [rowForm,pairMass,cos_two_mul,hc] at hF
  have hF' : 1 ≤ 4*(K+s^2) := by
    have := hF (by positivity)
    nlinarith
  refine ⟨hk,hk',hs,?_,hc,hr,he,hF'⟩
  by_contra! hh
  nlinarith [mul_nonneg (by linarith : 0 ≤ s-1/5) (by linarith : 0 ≤ 9/5-s)]

private theorem small_cover {K s X Y t : ℝ} (P : SmallPrimitive K s X Y)
    (ht : t < K+1) (z : Index₂) (hu : Upper z) (he : rowForm 1 s K z = t)
    (hv : pairMass X Y z ≠ 0) : z ∈ ({(1,0),(-1,1),(0,2)} : Finset Index₂) := by
  obtain ⟨hk,hk',hs,hs',hY,_,hE,hF⟩ := P
  obtain ⟨i,j⟩ := z
  change 0 < j ∨ j = 0 ∧ 0 < i at hu
  change (1*(i:ℝ)+s*j)^2+K*j^2 = t at he
  have hlow : 1/8 < K := by
    nlinarith [mul_nonneg (show 0 ≤ 1/5-s by linarith) (show 0 ≤ 1/5+s by linarith)]
  have hj : j ≤ 2 := by
    by_contra! hn
    have hj3 : (3:ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
    have hsq : (9:ℝ) ≤ (j:ℝ)^2 := by nlinarith [sq_nonneg ((j:ℝ)-3)]
    nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hsq),sq_nonneg ((i:ℝ)+s*j)]
  have hj0 : 0 ≤ j := by omega
  interval_cases j
  · norm_num at he
    have hi : i = 1 := by
      by_contra hn
      linarith [two_le_sq_of_two_le (show 2 ≤ i by omega)]
    simp [hi]
  · norm_num at he
    have hlow' : -1 ≤ i := by
      by_contra! hn
      have hh : (i:ℝ) ≤ -2 := by exact_mod_cast (show i ≤ -2 by omega)
      nlinarith [sq_nonneg ((i:ℝ)+s+1)]
    have hhigh' : i ≤ 0 := by
      by_contra! hn
      have hh : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
      nlinarith [sq_nonneg ((i:ℝ)+s-1)]
    interval_cases i
    · simp
    · simp [pairMass,hY] at hv
  · norm_num at he
    suffices hi : i = 0 by simp [hi]
    by_contra hn
    have hsq : (1-2*s)^2 ≤ ((i:ℝ)+s*2)^2 := by
      rcases lt_or_gt_of_ne hn with h | h
      · have hh : (i:ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
        rw [← neg_sq ((i:ℝ)+s*2)]
        apply (sq_le_sq₀ (by linarith) (by linarith)).mpr
        linarith
      · have hh : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
        apply (sq_le_sq₀ (by linarith) (by linarith)).mpr
        linarith
    nlinarith [sq_nonneg s]

/-- Below the upper endpoint the full shell sum has three possible contributions.
Each indicator is independent, so coincident indices add. -/
theorem SmallPrimitive.weight {K s X Y t : ℝ} (P : SmallPrimitive K s X Y) (ht : t < K+1) :
    coordWeight (rowForm 1 s K) X Y t =
      (if 1 = t then 2*(1+cos X) else 0) +
      (if K+(1-s)^2 = t then 2*(1-cos X) else 0) +
      (if 4*(K+s^2) = t then 4 else 0) := by
  classical
  rw [coordWeight_eval _ (small_cover P ht)]
  have hy := sin_eq_zero_iff_cos_eq.mpr (Or.inr P.extinct)
  have hE : (-1+s)^2+K = K+(1-s)^2 := by ring
  have hF : (s*2)^2+K*4 = 4*(K+s^2) := by ring
  norm_num [shellTerm,Upper,rowForm,pairMass,cos_add,cos_two_mul,P.extinct,hy,hE,hF]
  ring

private theorem small_shear_not_lt {K s w X Y U V : ℝ}
    (P : SmallPrimitive K s X Y) (D : SmallPrimitive K w U V)
    (he : ∀ t, 0 < t → coordWeight (rowForm 1 s K) X Y t = coordWeight (rowForm 1 w K) U V t)
    (hlt : s < w) : False := by
  have hs := P.shear_nonneg
  have hw := D.shear_bound
  have hw0 := D.shear_nonneg
  have hk := P.height_pos
  let E := K+(1-w)^2
  have h₁ : E < K+(1-s)^2 := by
    dsimp [E]; nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < 2-s-w)]
  have h₂ : E < K+1 := by
    dsimp [E]; nlinarith [mul_pos (by linarith : 0 < w) (by linarith : 0 < 2-w)]
  have h₃ : 4*(K+s^2) < 4*(K+w^2) := by
    nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < w+s)]
  have hE : 1 ≤ E := D.firstDiagonal
  have hF := P.firstDouble
  have hh := he E (by linarith)
  rw [P.weight h₂,D.weight h₂,if_neg h₁.ne',if_pos (rfl : K+(1-w)^2 = E)] at hh
  have hx := P.partialWeight
  have hu := D.partialWeight
  -- When E > 1, either lattice 1 has no mass, or F₁=E and F₂>E.
  split_ifs at hh <;> linarith [hx.1,hx.2,hu.1,hu.2]

theorem primitive_shear_small {K s w X Y U V : ℝ}
    (P : SmallPrimitive K s X Y) (D : SmallPrimitive K w U V)
    (he : ∀ t, 0 < t → coordWeight (rowForm 1 s K) X Y t = coordWeight (rowForm 1 w K) U V t) :
    s = w := by
  rcases lt_trichotomy s w with h | h | h
  · exact (small_shear_not_lt P D he h).elim
  · exact h
  · exact (small_shear_not_lt D P (fun t ht => (he t ht).symm) h).elim

#print axioms smallPrimitive_of_first
#print axioms SmallPrimitive.weight
#print axioms primitive_shear_small
end
end XrayMath.Pdf
