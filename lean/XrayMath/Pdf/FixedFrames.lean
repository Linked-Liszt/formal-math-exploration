import XrayMath.Pdf.FrameGeometry

namespace XrayMath.Pdf
open Real
open scoped RealInnerProductSpace
noncomputable section

/-- Integer columns of a basis change. -/
def indexPair (u v z : Index₂) : Index₂ :=
  (z.1*u.1+z.2*v.1,z.1*u.2+z.2*v.2)

def linPhase (X Y : ℝ) (z : Index₂) : ℝ := z.1*X+z.2*Y

theorem site_pair (e : Cell) (u v z : Index₂) :
    z.1 • site e u + z.2 • site e v = site e (indexPair u v z) := by
  simp only [site,indexPair,smul_add,add_smul,smul_smul]
  abel

theorem change_frame {b : Cell} {v : Plane} {R X Y : ℝ} {Q P : Index₂ → ℝ}
    (F : ShellFrame b v R Q X Y) (u w : Index₂)
    (det : u.1*w.2-u.2*w.1=1 ∨ u.1*w.2-u.2*w.1 = -1)
    (norm : ∀ z, Q (indexPair u w z) = P z) :
    Nonempty (ShellFrame b v R P (linPhase X Y u) (linPhase X Y w)) := by
  have surj : Function.Surjective (indexPair u w) := by
    intro z
    rcases det with h | h
    · exact ⟨(w.2*z.1-w.1*z.2,-u.2*z.1+u.1*z.2),Prod.ext
        (by dsimp [indexPair]; linear_combination z.1*h)
        (by dsimp [indexPair]; linear_combination z.2*h)⟩
    · exact ⟨(-w.2*z.1+w.1*z.2,u.2*z.1-u.1*z.2),Prod.ext
        (by dsimp [indexPair]; linear_combination -z.1*h)
        (by dsimp [indexPair]; linear_combination -z.2*h)⟩
  have hg : Generates (reciprocal b) (site F.basis u) (site F.basis w) := by
    intro x
    rw [← F.lat,basis_generates]
    constructor
    · rintro ⟨i,j,h⟩
      obtain ⟨z,hz⟩ := surj (i,j)
      exact ⟨z.1,z.2,by rw [site_pair,hz]; exact h⟩
    · rintro ⟨i,j,rfl⟩
      let z := indexPair u w (i,j)
      exact ⟨z.1,z.2,(site_pair F.basis u w (i,j)).symm⟩
  obtain ⟨e,h₀,h₁,hl⟩ := generates_cell hg
  have hphase (z : Index₂) : (angle (site F.basis z) v : Angle) = linPhase X Y z := by
    simp only [angle_site,linPhase,Angle.coe_add,← zsmul_eq_mul,Angle.coe_zsmul,F.phase₀,F.phase₁]
  refine ⟨⟨e,hl,?_,h₀ ▸ hphase u,h₁ ▸ hphase w⟩⟩
  intro z
  change ‖z.1 • e 0 + z.2 • e 1‖^2 = _
  rw [h₀,h₁,site_pair F.basis u w z,F.norm,norm]

namespace ShellFrame
variable {b c : Cell} {v w : Plane} {R B H X Y U V : ℝ}
variable (F : ShellFrame b v R (reducedForm B H) X Y)

def rephase {Q : Index₂ → ℝ} (E : ShellFrame b v R Q X Y) (hx : (X:Angle) = U)
    (hy : (Y:Angle) = V) : ShellFrame b v R Q U V :=
  ⟨E.basis,E.lat,E.norm,E.phase₀.trans hx,E.phase₁.trans hy⟩

include F in
theorem inverseFrame : Nonempty (ShellFrame b v R (reducedForm B H) (-X) (-Y)) := by
  have h := change_frame (P := reducedForm B H) F (-1,0) (0,-1) (by decide)
    (by intro z; simp [indexPair,gramForm] <;> ring)
  simpa [linPhase] using h

theorem reflectFrame (E : ShellFrame b v R (reducedForm 1 H) X Y) :
    Nonempty (ShellFrame b v R (reducedForm 1 H) X (X-Y)) := by
  have h := change_frame (P := reducedForm 1 H) E (1,0) (1,-1) (by decide)
    (by intro z; simp [indexPair,gramForm] <;> ring)
  simpa [linPhase,sub_eq_add_neg] using h

theorem rectFrame (E : ShellFrame b v R (reducedForm 0 H) X Y) :
    Nonempty (ShellFrame b v R (reducedForm 0 H) X (-Y)) := by
  have h := change_frame (P := reducedForm 0 H) E (1,0) (0,-1) (by decide)
    (by intro z; simp [indexPair,gramForm])
  simpa [linPhase] using h

theorem swapFrame (E : ShellFrame b v R (reducedForm B 1) X Y) :
    Nonempty (ShellFrame b v R (reducedForm B 1) Y X) := by
  have h := change_frame (P := reducedForm B 1) E (0,1) (1,0) (by decide)
    (by intro z; simp [indexPair,gramForm] <;> ring)
  simpa [linPhase] using h

/-- Take the same real representative of the first phase on both cells. -/
theorem align_first (E : ShellFrame c w R (reducedForm B H) U V) (hc : cos X = cos U) :
    ∃ V', Nonempty (ShellFrame c w R (reducedForm B H) X V') := by
  rcases Angle.cos_eq_iff_coe_eq_or_eq_neg.mp hc with h | h
  · exact ⟨V,⟨E.rephase h.symm rfl⟩⟩
  · obtain ⟨G⟩ := E.inverseFrame
    exact ⟨-V,⟨G.rephase (by simpa only [Angle.coe_neg] using h.symm) rfl⟩⟩

private theorem periods_of_phase {p q v w : Plane} (hh : (angle p v : Angle) = angle q w) :
    ∃ n : ℤ, (n:ℝ) = ⟪p,v⟫-⟪q,w⟫ := by
  have h : ((angle p v-angle q w : ℝ) : Angle) = 0 := by rw [Angle.coe_sub,hh,sub_self]
  obtain ⟨n,hn⟩ := Angle.coe_eq_zero_iff.mp h
  refine ⟨n,?_⟩
  change (n:ℝ) = _
  rw [zsmul_eq_mul] at hn
  unfold angle at hn
  apply mul_right_cancel₀ (mul_ne_zero two_ne_zero pi_ne_zero)
  linarith

theorem match_angles {Q : Index₂ → ℝ} (E : ShellFrame b v R Q X Y) (G : ShellFrame c w R Q U V)
    (hx : (X:Angle) = U) (hy : (Y:Angle) = V) : MatchingCharacters b c v w := by
  apply matching_of_basis_periods E.lat G.lat
    (sameGram_of_site_norm fun z => (E.norm z).trans (G.norm z).symm)
  intro i
  fin_cases i
  · exact periods_of_phase (E.phase₀.trans (hx.trans G.phase₀.symm))
  · exact periods_of_phase (E.phase₁.trans (hy.trans G.phase₁.symm))

include F in
theorem match_three (G : ShellFrame c w R (reducedForm B H) U V)
    (hx : cos X = cos U) (hy : cos Y = cos V) (hd : cos (Y-X) = cos (V-U)) :
    MatchingCharacters b c v w := by
  have hswap := Angle.cos_eq_iff_coe_eq_or_eq_neg.mp hd
  simp only [Angle.coe_sub] at hswap
  have h₁ := Angle.cos_eq_iff_coe_eq_or_eq_neg.mp hx
  have h₂ := Angle.cos_eq_iff_coe_eq_or_eq_neg.mp hy
  suffices h : ((X:Angle) = U ∧ (Y:Angle) = V) ∨
      ((X:Angle) = -(U:Angle) ∧ (Y:Angle) = -(V:Angle)) by
    rcases h with ⟨a,b⟩ | ⟨a,b⟩
    · exact F.match_angles G a b
    · obtain ⟨G'⟩ := G.inverseFrame
      exact F.match_angles G' (by simpa only [Angle.coe_neg] using a) (by simpa only [Angle.coe_neg] using b)
  rcases hswap with h | h
  · by_cases h₀ : (X:Angle) = U
    · exact Or.inl ⟨h₀,by simpa [h₀] using h⟩
    · exact Or.inr ⟨h₁.resolve_left h₀,h₂.resolve_left (fun h₃ => h₀ (by simpa [h₃] using h))⟩
  · rw [neg_sub] at h
    by_cases h₀ : (X:Angle) = -(U:Angle)
    · exact Or.inr ⟨h₀,by apply add_right_cancel (b := (U:Angle)); rw [h₀] at h; simpa [sub_eq_add_neg,add_comm (U:Angle) (-(V:Angle))] using h⟩
    · apply Or.inl
      refine ⟨h₁.resolve_right h₀,h₂.resolve_right (fun h₃ => h₀ ?_)⟩
      rw [h₃] at h
      have h' := congrArg Neg.neg h
      simpa [sub_eq_add_neg,add_comm] using h'

end ShellFrame

/-- Use a reduced cell on one side and carry it to the other side by the lattice
isometry. Both squared lengths use the same positive unit R. -/
theorem reduced_common_frames {b c : Cell} {v w : Plane} (hm : LatticeMatch b c) :
    ∃ R B H X Y U V, 0<R ∧ 0≤B ∧ B≤1 ∧ 1≤H ∧
      Nonempty (ShellFrame b v R (reducedForm B H) X Y) ∧
      Nonempty (ShellFrame c w R (reducedForm B H) U V) := by
  obtain ⟨L,hL⟩ := hm
  obtain ⟨p,q,hg,h₀,h₁,h₂⟩ := exists_reduced_generators (reciprocal b)
  obtain ⟨e,he₀,he₁,hl⟩ := generates_cell hg
  let f := e.map L.toLinearEquiv
  have hf (i : Fin 2) : f i = L (e i) := e.map_apply ..
  have hl' : lattice f = lattice (reciprocal c) := by
    ext y
    obtain ⟨x,rfl⟩ := L.surjective y
    rw [← hL,← hl,basis_generates,basis_generates]
    constructor
    · rintro ⟨i,j,h⟩
      exact ⟨i,j,L.injective (by rw [map_add,map_zsmul,map_zsmul,← hf,← hf]; exact h)⟩
    · rintro ⟨i,j,rfl⟩
      exact ⟨i,j,by rw [map_add,map_zsmul,map_zsmul,← hf,← hf]⟩
  let R := ‖p‖^2
  let B := 2*⟪p,q⟫/R
  let H := ‖q‖^2/R
  have hR : 0 < R := by dsimp [R]; rw [← he₀]; exact sq_pos_of_pos (norm_pos_iff.mpr (e.ne_zero 0))
  have hQ (z : Index₂) : ‖site e z‖^2 = R*reducedForm B H z := by
    rw [norm_site]; simp only [gramForm,he₀,he₁,B,H,R]
    field_simp [show ‖p‖ ≠ 0 by intro h; simp [R,h] at hR] <;> ring
  refine ⟨R,B,H,angle (e 0) v,angle (e 1) v,angle (f 0) w,angle (f 1) w,hR,
    div_nonneg (by linarith) hR.le,(div_le_one hR).mpr h₁,(one_le_div hR).mpr h₂,
    ⟨⟨e,hl,hQ,rfl,rfl⟩⟩,⟨⟨f,hl',?_,rfl,rfl⟩⟩⟩
  intro z
  rw [← hQ,show site f z = L (site e z) by simp [site,hf],L.norm_map]

#print axioms reduced_common_frames
#print axioms ShellFrame.match_three
end
end XrayMath.Pdf
