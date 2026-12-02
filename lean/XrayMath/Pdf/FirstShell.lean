import XrayMath.Pdf.Reciprocal
import XrayMath.Pdf.Reduction

namespace XrayMath.Pdf
open Real
open scoped RealInnerProductSpace

def Visible (v q : Plane) : Prop := 1 + cos (2*π*⟪q,v⟫) ≠ 0

/-- Positivity prevents cancellation of a visible direction by another on its shell. -/
theorem weight_ne_zero_iff (b : Cell) (v : Plane) (t : ℝ) :
    weight b v t ≠ 0 ↔ ∃ q ∈ shell (reciprocal b) 0 t, Visible v q := by
  classical
  unfold weight
  constructor
  · intro h
    obtain ⟨q,hq,hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨q,(shell_finite _ _ _).mem_toFinset.mp hq,hv⟩
  · rintro ⟨q,hq,hv⟩
    apply ne_of_gt
    apply Finset.sum_pos'
    · intro q _
      linarith [neg_one_le_cos (2*π*⟪q,v⟫)]
    · exact ⟨q,(shell_finite _ _ _).mem_toFinset.mpr hq,
        lt_of_le_of_ne (by linarith [neg_one_le_cos (2*π*⟪q,v⟫)]) hv.symm⟩

private lemma visible_double {v q : Plane} (h : ¬ Visible v q) : Visible v (2 • q) := by
  have he : 1+cos (2*π*⟪q,v⟫) = 0 := not_ne_iff.mp h
  unfold Visible
  rw [two_smul, inner_add_left, show 2*π*(⟪q,v⟫+⟪q,v⟫) = 2*(2*π*⟪q,v⟫) by ring,
    double_visibility he]
  norm_num

/-- The positive visible shell indices have a least member for any cell and offset. -/
theorem exists_first_visible (b : Cell) (v : Plane) :
    ∃ r, IsLeast {t | 0 < t ∧ weight b v t ≠ 0} r := by
  let a := reciprocal b 0
  have ha : a ∈ lattice (reciprocal b) := Submodule.subset_span ⟨0,rfl⟩
  have hn : a ≠ 0 := (reciprocal b).ne_zero 0
  have witness : ∃ q ∈ lattice (reciprocal b), q ≠ 0 ∧ Visible v q := by
    by_cases h : Visible v a
    · exact ⟨a,ha,hn,h⟩
    · exact ⟨2 • a,(lattice _).nsmul_mem ha 2,by simpa only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat] using
        (show (2:ℝ) • a ≠ 0 from smul_ne_zero two_ne_zero hn),visible_double h⟩
  obtain ⟨q,hq,hq0,hv⟩ := witness
  have hw : weight b v (‖q‖^2) ≠ 0 := (weight_ne_zero_iff ..).mpr ⟨q,⟨hq,by simp⟩,hv⟩
  let S := {t | 0 < t ∧ weight b v t ≠ 0 ∧ t ≤ ‖q‖^2}
  have hf : S.Finite := (weight_support_finite b v _).subset fun _ h => h.2
  obtain ⟨r,hr,hmin⟩ := Set.exists_min_image S id hf
    ⟨_,sq_pos_of_pos (norm_pos_iff.mpr hq0),hw,le_rfl⟩
  refine ⟨r,⟨hr.1,hr.2.1⟩,?_⟩
  rintro t ⟨ht,hw'⟩
  by_cases ha : t ≤ ‖q‖^2
  · exact hmin t ⟨ht,hw',ha⟩
  · exact hr.2.2.trans (le_of_not_ge ha)

/-- A nonzero lattice vector is a positive multiple of the first generator of
a lattice basis. The second generator is obtained by an integral Bézout matrix. -/
theorem primitive_direction (b : Cell) {x : Plane} (hx : x ∈ lattice b) (hn : x ≠ 0) :
    ∃ (d : ℕ) (p q : Plane), 0 < d ∧ Generates b p q ∧ x = (d:ℤ) • p := by
  obtain ⟨i,j,hx'⟩ := (basis_generates b x).mp hx
  let d := i.gcd j
  have hd : 0 < d := by
    by_contra! h
    have hz : i.gcd j = 0 := Nat.eq_zero_of_le_zero h
    obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp hz
    exact hn (by simpa using hx'.symm)
  have hd' : (d:ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨u,hu⟩ := Int.gcd_dvd_left i j
  obtain ⟨v,hv⟩ := Int.gcd_dvd_right i j
  change i = (d:ℤ)*u at hu
  change j = (d:ℤ)*v at hv
  let a := i.gcdA j
  let c := i.gcdB j
  have hbez : u*a + v*c = 1 := by
    apply mul_left_cancel₀ hd'
    calc (d:ℤ)*(u*a+v*c) = i*a+j*c := by rw [hu,hv]; ring
         _ = d*1 := by simpa only [mul_one] using (Int.gcd_eq_gcd_ab i j).symm
  let p := u • b 0 + v • b 1
  let q := (-c) • b 0 + a • b 1
  refine ⟨d,p,q,hd,?_,?_⟩
  · intro z
    rw [basis_generates b z]
    constructor
    · rintro ⟨m,n,rfl⟩
      refine ⟨a*m+c*n, -v*m+u*n,?_⟩
      have h₁ : (a*m+c*n)*u+(-v*m+u*n)*(-c) = m := by linear_combination m*hbez
      have h₂ : (a*m+c*n)*v+(-v*m+u*n)*a = n := by linear_combination n*hbez
      simp only [p,q,smul_add,smul_smul]
      rw [add_add_add_comm, ← add_smul, ← add_smul, h₁,h₂]
    · rintro ⟨m,n,rfl⟩
      refine ⟨m*u+n*(-c),m*v+n*a,?_⟩
      simp only [p,q,add_smul,smul_add,smul_smul]
      abel
  · rw [← hx',show i = (d:ℤ)*u from hu,show j = (d:ℤ)*v from hv]
    simp only [p,smul_add,smul_smul]

/-- Actual first visible vectors extend to a generating pair either directly or
after halving. In the latter case the half-vector is extinct. -/
theorem first_shell_generators (b : Cell) (v x : Plane)
    (hx : x ∈ lattice (reciprocal b))
    (hm : IsLeast {t | 0 < t ∧ weight b v t ≠ 0} (‖x‖^2)) :
    ∃ p q, Generates (reciprocal b) p q ∧ (x = p ∨ x = (2:ℤ) • p ∧ ¬ Visible v p) := by
  have hx0 : x ≠ 0 := by intro h; simpa [h] using hm.1.1
  obtain ⟨d,p,q,hd,hg,hdx⟩ := primitive_direction _ hx hx0
  have hp : 0 < ‖p‖^2 := by
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    intro h
    exact hx0 (by simp [hdx,h])
  have hnorm : ‖x‖^2 = (d:ℝ)^2*‖p‖^2 := by
    rw [hdx, ← Int.cast_smul_eq_zsmul ℝ]; simp [norm_smul,mul_pow]
  refine ⟨p,q,hg,?_⟩
  by_cases hd1 : d = 1
  · exact Or.inl (by simpa [hd1] using hdx)
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have hfirst (y : Plane) (hy : y ∈ lattice (reciprocal b)) (hy' : 0 < ‖y‖^2) (hvis : Visible v y) :
      ‖x‖^2 ≤ ‖y‖^2 := hm.2 ⟨hy',(weight_ne_zero_iff ..).mpr ⟨y,⟨hy,by simp⟩,hvis⟩⟩
  have he : ¬Visible v p := by
    intro h
    have hh := hfirst p hg.mem.1 hp h
    rw [hnorm] at hh
    have hc := (mul_le_iff_le_one_left hp).mp hh
    nlinarith [sq_nonneg ((d:ℝ)-2)]
  have hh := hfirst (2 • p) ((lattice _).nsmul_mem hg.mem.1 2)
    (by simpa [← Nat.cast_smul_eq_nsmul ℝ, norm_smul,mul_pow] using (show 0 < (2:ℝ)^2 * ‖p‖^2 by positivity))
    (visible_double he)
  rw [hnorm, ← Nat.cast_smul_eq_nsmul ℝ] at hh
  simp only [norm_smul,mul_pow,Nat.cast_ofNat,Real.norm_ofNat] at hh
  have hc := (mul_le_mul_iff_left₀ hp).mp hh
  have hdle : d ≤ 2 := by
    by_contra! h
    have h₃ : (3:ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
    nlinarith [sq_nonneg ((d:ℝ)-3)]
  exact Or.inr ⟨by simpa [show d = 2 by omega] using hdx,he⟩

#print axioms first_shell_generators
#print axioms exists_first_visible
end XrayMath.Pdf
