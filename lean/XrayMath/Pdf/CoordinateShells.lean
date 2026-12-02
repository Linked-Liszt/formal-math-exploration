import XrayMath.Pdf.Reduction
import XrayMath.Pdf.ShellResidual

/-! Reindex finite Euclidean shell sums by integer coordinates in a generating basis.
The upper half-plane contains one representative of every nonzero antipodal pair. -/
namespace XrayMath.Pdf
open Real
open scoped RealInnerProductSpace
noncomputable section

def site (e : Cell) (z : Index₂) : Plane := z.1 • e 0 + z.2 • e 1

theorem site_injective (e : Cell) : Function.Injective (site e) := by
  rintro ⟨i,j⟩ ⟨m,n⟩ he
  have h (a : Fin 2) := congrArg (fun x => e.repr x a) he
  exact Prod.ext (by simpa [site, ← Int.cast_smul_eq_zsmul ℝ] using h 0)
    (by simpa [site, ← Int.cast_smul_eq_zsmul ℝ] using h 1)

theorem generates_cell {b : Cell} {p q : Plane} (hg : Generates b p q) :
    ∃ e : Cell, e 0 = p ∧ e 1 = q ∧ lattice e = lattice b := by
  let f : Fin 2 → Plane := ![p,q]
  let S := Submodule.span ℝ (Set.range f)
  have hp : p ∈ S := Submodule.subset_span ⟨0,rfl⟩
  have hq : q ∈ S := Submodule.subset_span ⟨1,rfl⟩
  have hs : ⊤ ≤ S := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨m,n,he⟩ := (hg (b i)).mp (Submodule.subset_span ⟨i,rfl⟩)
    rw [← he]
    exact S.add_mem (S.toAddSubgroup.zsmul_mem hp _) (S.toAddSubgroup.zsmul_mem hq _)
  let e : Cell := basisOfTopLeSpanOfCardEqFinrank f hs (by simp)
  have he : ⇑e = f := coe_basisOfTopLeSpanOfCardEqFinrank ..
  have h₀ : e 0 = p := congrFun he 0
  have h₁ : e 1 = q := congrFun he 1
  exact ⟨e,h₀,h₁,Submodule.ext fun x => by rw [basis_generates e x,hg x,h₀,h₁]⟩

theorem norm_linear_pair (p q : Plane) (u v : ℝ) :
    ‖u • p + v • q‖^2 = ‖p‖^2*u^2 + 2*⟪p,q⟫*u*v + ‖q‖^2*v^2 := by
  rw [norm_add_sq_real]
  simp [norm_smul,real_inner_smul_left,real_inner_smul_right,mul_pow]
  ring

theorem norm_site (e : Cell) (z : Index₂) :
    ‖site e z‖^2 = gramForm (‖e 0‖^2) (2*⟪e 0,e 1⟫) (‖e 1‖^2) z := by
  simp only [site, ← Int.cast_smul_eq_zsmul ℝ, norm_linear_pair, gramForm]

def angle (q v : Plane) := 2*π*⟪q,v⟫

theorem weight_coordinates (b e : Cell) (hl : lattice e = lattice (reciprocal b))
    (v : Plane) (Q : Index₂ → ℝ) {R : ℝ} (hR : 0 < R)
    (hQ : ∀ z, ‖site e z‖^2 = R * Q z) {t : ℝ} (ht : 0 < t) :
    weight b v (R*t) = coordWeight Q (angle (e 0) v) (angle (e 1) v) t := by
  classical
  let S := (shell_finite (reciprocal b) 0 (R*t)).toFinset
  let T := S.preimage (site e) (site_injective e).injOn
  have hT (z : Index₂) : z ∈ T ↔ Q z = t := by
    have hm : site e z ∈ lattice (reciprocal b) := hl ▸ (basis_generates e _).mpr ⟨_,_,rfl⟩
    simp [T,S,shell,hm,hQ,hR.ne']
  have hneg (z : Index₂) : site e (-z) = -site e z := by
    simp [site,add_comm]
  have hinv (z : Index₂) : -z ∈ T ↔ z ∈ T := by
    simp only [T, Finset.mem_preimage, S, Set.Finite.mem_toFinset, shell, Set.mem_ofPred_eq,
      hneg, neg_mem_iff, add_zero, norm_neg]
  have hzero : (0 : Index₂) ∉ T := by
    simp [T,S,shell,site,hR.ne', ht.ne']
  let U := T.filter Upper
  let N := T.filter (fun z => ¬Upper z)
  have hsum : (∑ z ∈ T, (1+cos (angle (site e z) v))) = weight b v (R*t) := by
    unfold weight
    apply Finset.sum_nbij (site e)
    · intro z hz; exact Finset.mem_preimage.mp hz
    · exact (site_injective e).injOn
    · intro x hx
      have hm := ((shell_finite ..).mem_toFinset.mp hx).1
      rw [← hl] at hm
      obtain ⟨i,j,h⟩ := (basis_generates e x).mp hm
      exact ⟨(i,j),Finset.mem_preimage.mpr (show i • e 0 + j • e 1 ∈ S from h.symm ▸ hx),h⟩
    · intros; rfl
  have hpair : ∑ z ∈ N, (1+cos (angle (site e z) v)) =
      ∑ z ∈ U, (1+cos (angle (site e z) v)) := by
    apply Finset.sum_nbij' (fun z => -z) (fun z => -z)
    · rintro ⟨i,j⟩ hz
      obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hz
      have hne : (i,j) ≠ (0,0) := fun h => hzero (show (0,0) ∈ T by rw [← h]; exact hm)
      apply Finset.mem_filter.mpr
      exact ⟨(hinv _).mpr hm, by simp [Upper] at hn ⊢; grind⟩
    · rintro ⟨i,j⟩ hz
      obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨(hinv _).mpr hm, by simp [Upper] at hn ⊢; omega⟩
    · simp
    · simp
    · intro z _
      simp [hneg,angle]
  rw [coordWeight_eval U (fun z hu he _ => Finset.mem_filter.mpr ⟨(hT z).mpr he,hu⟩)]
  rw [← hsum, ← T.sum_filter_add_sum_filter_not Upper (fun z => 1+cos (angle (site e z) v)), show T.filter Upper = U from rfl,
    show T.filter (fun z => ¬Upper z) = N from rfl, hpair, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨hm,hu⟩ := Finset.mem_filter.mp hz
  simp only [shellTerm,hu,(hT z).mp hm,and_self,ite_true,pairMass,angle,site,
    ← Int.cast_smul_eq_zsmul ℝ,inner_add_left,real_inner_smul_left]
  ring_nf

theorem angle_site (e : Cell) (v : Plane) (z : Index₂) :
    angle (site e z) v = z.1*angle (e 0) v + z.2*angle (e 1) v := by
  simp only [angle,site,← Int.cast_smul_eq_zsmul ℝ,inner_add_left,real_inner_smul_left]; ring

theorem angle_pair_sum (p q v : Plane) : angle (p+q) v = angle p v + angle q v := by
  simp [angle,inner_add_left,mul_add]

/-- A coordinate chart on the actual reciprocal lattice, in units of squared length R. -/
structure ShellFrame (b : Cell) (v : Plane) (R : ℝ) (Q : Index₂ → ℝ) (X Y : ℝ) where
  basis : Cell
  lat : lattice basis = lattice (reciprocal b)
  norm : ∀ z, ‖site basis z‖^2 = R*Q z
  phase₀ : (angle (basis 0) v : Angle) = X
  phase₁ : (angle (basis 1) v : Angle) = Y

namespace ShellFrame
variable {b : Cell} {v : Plane} {R X Y : ℝ} {Q : Index₂ → ℝ}
variable (F : ShellFrame b v R Q X Y)
include F
theorem weights (hR : 0 < R) {t : ℝ} (ht : 0 < t) :
    weight b v (R*t) = coordWeight Q X Y t := by
  rw [weight_coordinates b F.basis F.lat v Q hR F.norm ht,coordWeight_mass,coordWeight_mass,
    pairMass_angle_congr F.phase₀ F.phase₁]
end ShellFrame

theorem frame_weights_eq {b c : Cell} {v w : Plane} {R X Y U V : ℝ} {P Q : Index₂ → ℝ}
    (F : ShellFrame b v R P X Y) (G : ShellFrame c w R Q U V) (hR : 0 < R)
    (he : ∀ t, weight b v t = weight c w t) {t : ℝ} (ht : 0 < t) :
    coordWeight P X Y t = coordWeight Q U V t := (F.weights hR ht).symm.trans ((he _).trans (G.weights hR ht))

#print axioms weight_coordinates
end
end XrayMath.Pdf
