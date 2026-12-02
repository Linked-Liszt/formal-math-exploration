import XrayMath.Pdf.CoordinateShells
import XrayMath.Pdf.Reciprocal

namespace XrayMath.Pdf
open Real
open scoped RealInnerProductSpace
noncomputable section

theorem Generates.reduce_right {b : Cell} {p q : Plane} (hg : Generates b p q) (n : ℤ) :
    Generates b p (q-n • p) := by
  intro x
  rw [hg]
  constructor
  · rintro ⟨i,j,rfl⟩
    exact ⟨i+j*n,j,by rw [add_smul,smul_sub,smul_smul]; abel⟩
  · rintro ⟨i,j,rfl⟩
    exact ⟨i-j*n,j,by rw [sub_smul,smul_sub,smul_smul]; abel⟩

theorem reduced_completion {b : Cell} {p q : Plane} (hg : Generates b p q) (hp : p ≠ 0) :
    ∃ e : Cell, e 0 = p ∧ lattice e = lattice b ∧ 0 ≤ ⟪e 0,e 1⟫ ∧
      2*⟪e 0,e 1⟫ ≤ ‖e 0‖^2 := by
  let A := ‖p‖^2
  have hA : 0 < A := sq_pos_of_pos (norm_pos_iff.mpr hp)
  let x := ⟪p,q⟫/A
  let n := round x
  let r := q-n • p
  have hr : ⟪p,r⟫ = (x-n)*A := by
    simp only [r,inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,
      real_inner_self_eq_norm_sq,x,sub_mul,div_mul_cancel₀ _ hA.ne',A]
  have hb := abs_le.mp (abs_sub_round x)
  obtain ⟨u,hg',hu,hle⟩ : ∃ u, Generates b p u ∧ 0 ≤ ⟪p,u⟫ ∧ 2*⟪p,u⟫ ≤ A := by
    have h₁ := mul_le_mul_of_nonneg_right hb.1 hA.le
    have h₂ := mul_le_mul_of_nonneg_right hb.2 hA.le
    change -(1/2)*A ≤ (x-n)*A at h₁
    change (x-n)*A ≤ 1/2*A at h₂
    rcases le_or_gt 0 ⟪p,r⟫ with h | h
    · exact ⟨r,hg.reduce_right n,h,by linarith⟩
    · exact ⟨-r,(hg.reduce_right n).neg_right,by simp [h.le],by rw [inner_neg_right]; linarith⟩
  obtain ⟨e,he₀,he₁,hl⟩ := generates_cell hg'
  exact ⟨e,he₀,hl,he₀ ▸ he₁ ▸ hu,he₀ ▸ he₁ ▸ hle⟩

private theorem area_index (e b : Cell) (hl : lattice e ≤ lattice b) :
    ∃ d : ℤ, cellArea e ^ 2 = (d:ℝ)^2 * cellArea b ^ 2 := by
  obtain ⟨i,j,h₀⟩ := (basis_generates b _).mp (hl (Submodule.subset_span ⟨0,rfl⟩ :
    e 0 ∈ lattice e))
  obtain ⟨m,n,h₁⟩ := (basis_generates b _).mp (hl (Submodule.subset_span ⟨1,rfl⟩ :
    e 1 ∈ lattice e))
  refine ⟨i*n-j*m,?_⟩
  rw [cellArea_sq,cellArea_sq,← h₀,← h₁]
  simp only [← Int.cast_smul_eq_zsmul ℝ,norm_linear_pair,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm (b 1) (b 0)]
  push_cast
  ring

theorem cellArea_antitone {e b : Cell} (hl : lattice e ≤ lattice b) : cellArea b ≤ cellArea e := by
  obtain ⟨d,hd⟩ := area_index e b hl
  have hd' : d ≠ 0 := by
    rintro rfl
    simp [(cellArea_pos e).ne'] at hd
  have hi : (1:ℝ) ≤ (d:ℝ)^2 := by
    exact_mod_cast (show 1 ≤ d^2 by have := sq_pos_of_ne_zero hd'; omega)
  nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (cellArea b)),cellArea_pos b,cellArea_pos e]

theorem cellArea_of_lattice_eq {e b : Cell} (hl : lattice e = lattice b) : cellArea e = cellArea b :=
  le_antisymm (cellArea_antitone hl.ge) (cellArea_antitone hl.le)

def SameGram (e f : Cell) : Prop :=
  ‖e 0‖^2 = ‖f 0‖^2 ∧ ⟪e 0,e 1⟫ = ⟪f 0,f 1⟫ ∧ ‖e 1‖^2 = ‖f 1‖^2

theorem gram_isometry {e f : Cell} (hg : SameGram e f) :
    ∃ F : Plane ≃ₗᵢ[ℝ] Plane, (∀ i, F (e i) = f i) ∧
      ∀ q, q ∈ lattice e ↔ F q ∈ lattice f := by
  let L := e.equiv f (Equiv.refl _)
  have h (i : Fin 2) : L (e i) = f i := e.equiv_apply ..
  have hnorm (x : Plane) : ‖L x‖ = ‖x‖ := by
    obtain ⟨h₀,h₁,h₂⟩ := hg
    have hx : e.repr x 0 • e 0 + e.repr x 1 • e 1 = x := by
      simpa only [Fin.sum_univ_two] using e.sum_repr x
    conv => lhs; rw [← hx, map_add, map_smul,map_smul,h,h]
    conv => rhs; rw [← hx]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [norm_linear_pair,h₀,h₁,h₂]
  let F : Plane ≃ₗᵢ[ℝ] Plane := { L with norm_map' := hnorm }
  refine ⟨F,h,fun x => ?_⟩
  rw [basis_generates e x,basis_generates f (F x)]
  constructor
  · rintro ⟨i,j,rfl⟩
    exact ⟨i,j,by change _ = L _; rw [map_add,map_zsmul,map_zsmul,h,h]⟩
  · rintro ⟨i,j,he⟩
    exact ⟨i,j,L.injective (by rw [map_add,map_zsmul,map_zsmul,h,h]; exact he)⟩

theorem matching_of_basis_periods {b c e f : Cell} {v w : Plane}
    (hl : lattice e = lattice (reciprocal b)) (hr : lattice f = lattice (reciprocal c))
    (hg : SameGram e f) (hp : ∀ i, ∃ n : ℤ, (n:ℝ) = ⟪e i,v⟫ - ⟪f i,w⟫) :
    MatchingCharacters b c v w := by
  obtain ⟨F,hF,hmem⟩ := gram_isometry hg
  refine ⟨F,by simpa only [← hl,← hr] using hmem,?_⟩
  intro x hx
  obtain ⟨i,j,rfl⟩ := (basis_generates e x).mp (hl.symm ▸ hx)
  obtain ⟨m,hm⟩ := hp 0
  obtain ⟨n,hn⟩ := hp 1
  change (m:ℝ) = _ at hm
  change (n:ℝ) = _ at hn
  exact ⟨i*m+j*n,by
    simp only [map_add,map_smul,hF, ← Int.cast_smul_eq_zsmul ℝ,inner_add_left,real_inner_smul_left]
    push_cast
    rw [hm,hn]; ring⟩

def LatticeMatch (b c : Cell) : Prop := ∃ F : Plane ≃ₗᵢ[ℝ] Plane,
  ∀ q, q ∈ lattice (reciprocal b) ↔ F q ∈ lattice (reciprocal c)

theorem sameGram_of_site_norm {e f : Cell} (h : ∀ z, ‖site e z‖^2 = ‖site f z‖^2) : SameGram e f := by
  have h₀ := h (1,0)
  have h₁ := h (0,1)
  have h₂ := h (1,1)
  simp only [norm_site,gramForm] at h₀ h₁ h₂
  norm_num at h₀ h₁ h₂
  rw [h₀,h₁] at h₂
  exact ⟨by rw [h₀],by linarith,by rw [h₁]⟩

theorem match_of_frames {b c : Cell} {v w : Plane} {R X Y U V : ℝ} {Q : Index₂ → ℝ}
    (F : ShellFrame b v R Q X Y) (G : ShellFrame c w R Q U V) : LatticeMatch b c := by
  obtain ⟨L,_,hl⟩ := gram_isometry (sameGram_of_site_norm (fun z => (F.norm z).trans (G.norm z).symm))
  exact ⟨L,by simpa only [F.lat,G.lat] using hl⟩

#print axioms reduced_completion
#print axioms cellArea_of_lattice_eq
#print axioms gram_isometry
#print axioms matching_of_basis_periods
end
end XrayMath.Pdf
