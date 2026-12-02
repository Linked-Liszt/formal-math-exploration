import XrayMath.Pdf.CenteredRow

namespace XrayMath.Pdf
open Real
open scoped Classical
noncomputable section

/-- Restore both antipodes before a change of coordinates that may change their
chosen representatives. -/
theorem full_shell_sum {Q : Index₂ → ℝ} (hf : FiniteLevel Q) (hneg : ∀ z, Q (-z) = Q z)
    {t : ℝ} (hzero : Q 0 ≠ t) {f : Index₂ → ℝ} (hEven : ∀ z, f (-z) = f z) :
    ∑ z ∈ (hf t).toFinset, f z = 2*massOn Q f t := by
  let T := (hf t).toFinset
  let U := T.filter Upper
  let N := T.filter (fun z => ¬Upper z)
  have ht (z : Index₂) : z ∈ T ↔ Q z = t := (hf t).mem_toFinset
  have hpos (z : Index₂) (hz : z ∈ T) : Upper (-z) ↔ ¬Upper z := by
    have hn : z ≠ 0 := fun h => hzero (h ▸ (ht z).mp hz)
    obtain ⟨i,j⟩ := z
    simp [Upper] at *
    grind
  have hsum : ∑ z ∈ N, f z = ∑ z ∈ U, f z := by
    apply Finset.sum_nbij' (fun z => -z) (fun z => -z)
    · intro z hz
      obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨(ht _).mpr ((hneg z).trans ((ht z).mp hm)),(hpos z hm).mpr hn⟩
    · intro z hz
      obtain ⟨hm,hu⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨(ht _).mpr ((hneg z).trans ((ht z).mp hm)),fun hn => (hpos z hm).mp hn hu⟩
    · simp
    · simp
    · intro z _; exact (hEven z).symm
  have hU : ∑ z ∈ U, f z = massOn Q f t := by
    rw [massOn_eval U (fun z hu he _ => Finset.mem_filter.mpr ⟨(ht z).mpr he,hu⟩)]
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨hm,hu⟩ := Finset.mem_filter.mp hz
    simp [hu,(ht z).mp hm]
  change ∑ z ∈ T, f z = _
  rw [← T.sum_filter_add_sum_filter_not Upper f,show T.filter Upper = U from rfl,
    show T.filter (fun z => ¬Upper z) = N from rfl,hsum,hU,two_mul]

/-- A pure lattice embedded as the even-first-coordinate sublattice has precisely
the spectrum of the half-lattice character on the full cell. -/
theorem pure_index_two {P Q : Index₂ → ℝ} (hp : FiniteLevel P) (hq : FiniteLevel Q)
    (pe : ∀ z, P (-z) = P z) (qe : ∀ z, Q (-z) = Q z)
    (M : Index₂ → Index₂) (inj : Function.Injective M)
    (image : ∀ z, Even z.1 ↔ ∃ y, M y = z) (norm : ∀ z, Q (M z) = P z)
    {t : ℝ} (hp₀ : P 0 ≠ t) (hq₀ : Q 0 ≠ t) :
    coordWeight P 0 0 t = coordWeight Q π 0 t := by
  have mass (z : Index₂) : pairMass π 0 z = if Even z.1 then (4:ℝ) else 0 := by
    rcases z with ⟨i,j⟩; rw [pi_mass]; split_ifs <;> norm_num
  have evenP (z : Index₂) : pairMass 0 0 (-z) = pairMass 0 0 z := by simp [pairMass]
  have evenQ (z : Index₂) : pairMass π 0 (-z) = pairMass π 0 z := by simp [mass]
  rw [coordWeight_mass,coordWeight_mass]
  apply mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)
  rw [← full_shell_sum hp pe hp₀ evenP,← full_shell_sum hq qe hq₀ evenQ]
  let S := (hp t).toFinset
  let T := (hq t).toFinset
  have hfilter : ∑ z ∈ T, pairMass π 0 z = ∑ z ∈ T.filter (fun z => Even z.1), pairMass π 0 z := by
    exact (Finset.sum_subset (Finset.filter_subset ..) (fun z hz hn => by
      rw [mass]; exact if_neg (fun he => hn (Finset.mem_filter.mpr ⟨hz,he⟩)))).symm
  rw [hfilter]
  apply Finset.sum_nbij M
  · intro z hz
    exact Finset.mem_filter.mpr ⟨(hq t).mem_toFinset.mpr ((norm z).trans ((hp t).mem_toFinset.mp hz)),
      (image _).mpr ⟨z,rfl⟩⟩
  · exact inj.injOn
  · intro z hz
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
    obtain ⟨y,rfl⟩ := (image z).mp he
    exact ⟨y,(hp t).mem_toFinset.mpr ((norm y).symm.trans ((hq t).mem_toFinset.mp hm)),rfl⟩
  · intro z _
    rw [mass,if_pos ((image _).mpr ⟨z,rfl⟩)]
    norm_num [pairMass]

private theorem centered_neg (A H : ℝ) (z : Index₂) :
    centeredForm A H (-z) = centeredForm A H z := by simp only [centeredForm,show (-z).1 = -z.1 from rfl,show (-z).2 = -z.2 from rfl,Int.cast_neg]; ring

private theorem row_neg (a s H : ℝ) (z : Index₂) : rowForm a s H (-z) = rowForm a s H z := by
  simp [rowForm]; ring

private theorem centered_contradiction {K s A H X : ℝ} (hk : 0 < K) (hA : 0 < A) (hH : 0 < H)
    (hx : sin X ≠ 0) (M : Index₂ → Index₂) (inj : Function.Injective M)
    (image : ∀ z, Even z.1 ↔ ∃ y, M y = z)
    (norm : ∀ z, centeredForm A H (M z) = rowForm 1 s (4*K) z)
    (he : ∀ t, 0 < t → coordWeight (rowForm 1 s (4*K)) 0 0 t = coordWeight (centeredForm A H) π X t) :
    False := by
  have ht : 0 < 4*H := by positivity
  have h := pure_index_two (finiteLevel_row (s := s) one_pos (show 0 < 4*K by positivity))
    (finiteLevel_centered hA hH) (row_neg 1 s (4*K)) (centered_neg A H) M inj image norm
    (t := 4*H) (by simpa [rowForm] using ht.ne) (by simpa [centeredForm] using ht.ne)
  have hh := centered_even_shell hA hH (h.symm.trans (he _ ht))
  simp only [mul_zero,cos_zero,cos_two_mul] at hh
  exact hx (by nlinarith [sin_sq_add_cos_sq X])

theorem double_index_two_exclusion {K Y : ℝ} (hk : 0 < K) (hy : sin Y ≠ 0)
    (he : ∀ t, 0 < t → coordWeight (rowForm 1 (1/4) (4*K)) 0 0 t =
      coordWeight (rowForm (1/2) (1/4) (4*K)) π Y t) : False := by
  let M : Index₂ → Index₂ := fun z => (2*z.1,z.2)
  have hQ : rowForm (1/2) (1/4) (4*K) = centeredForm (1/4) (4*K) := by
    funext z; simp only [rowForm,centeredForm]; ring
  rw [hQ] at he
  apply centered_contradiction hk (by norm_num) (by positivity) hy M _ _ _ he
  · rintro ⟨i,j⟩ ⟨m,n⟩ h; simp [M] at h; exact Prod.ext h.1 h.2
  · rintro ⟨i,j⟩
    constructor
    · rintro ⟨m,h⟩
      exact ⟨(m,j),Prod.ext (by simp [M]; omega) rfl⟩
    · rintro ⟨⟨m,n⟩,h⟩; exact ⟨m,by simpa [M,two_mul] using (congrArg Prod.fst h).symm⟩
  · intro z; simp [M,rowForm,centeredForm]; ring

theorem paired_index_two_exclusion {K s C X : ℝ} (hk : 0 < K) (hc : 0 < C) (hc' : C < 1)
    (hK : K = C-C^2/4) (hs : s = C ∨ s = 1-C) (hx : sin X ≠ 0)
    (he : ∀ t, 0 < t → coordWeight (rowForm 1 s (4*K)) 0 0 t =
      coordWeight (pairedForm C) π X t) : False := by
  have hH : 0 < 1-C/4 := by linarith
  rcases hs with rfl | rfl
  · let M : Index₂ → Index₂ := fun z => (2*z.2,z.1)
    apply centered_contradiction hk hc hH hx M _ _ _ he
    · rintro ⟨i,j⟩ ⟨m,n⟩ h; simp [M] at h; exact Prod.ext h.2 h.1
    · rintro ⟨i,j⟩
      constructor
      · rintro ⟨m,h⟩; exact ⟨(j,m),Prod.ext (by simp [M]; omega) rfl⟩
      · rintro ⟨⟨m,n⟩,h⟩; exact ⟨n,by simpa [M,two_mul] using (congrArg Prod.fst h).symm⟩
    · intro z; simp [M,centeredForm,rowForm,hK]; ring
  · let M : Index₂ → Index₂ := fun z => (-2*z.2,z.1+z.2)
    apply centered_contradiction hk hc hH hx M _ _ _ he
    · rintro ⟨i,j⟩ ⟨m,n⟩ h; simp [M] at h; ext <;> omega
    · rintro ⟨i,j⟩
      constructor
      · rintro ⟨m,h⟩; exact ⟨(j+m,-m),Prod.ext (by simp [M]; omega) (by simp [M])⟩
      · rintro ⟨⟨m,n⟩,h⟩; exact ⟨-n,by have := congrArg Prod.fst h; simp [M] at this; omega⟩
    · intro z; simp [M,centeredForm,rowForm,hK]; ring

#print axioms pure_index_two
#print axioms double_index_two_exclusion
#print axioms paired_index_two_exclusion
end
end XrayMath.Pdf
