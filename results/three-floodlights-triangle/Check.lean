import Mathlib
import XrayMath.Floodlights.Statement

/-! Cyclic, edge-aligned illumination of the closed convex hull in the complex plane. -/
namespace TriangleLights
noncomputable section
open Real Set EuclideanGeometry
open scoped EuclideanGeometry BigOperators
abbrev I := Fin 3
abbrev Table := I → I → I

/-- Every row is an assignment, and each corner sees every aperture once. -/
def Balanced (r : Table) : Prop :=
  (∀ k, Function.Bijective (r k)) ∧ (∀ i, Function.Bijective (fun k => r k i))

def ComputationalLemma : Prop := ∃ r : Table, Balanced r

theorem certificate : ComputationalLemma :=
  ⟨fun k i => i + k, fun k => (Equiv.addRight k).bijective,
    fun i => (Equiv.addLeft i).bijective⟩

private def L (x : ℝ) := log (sin x)

private lemma jensen (A : I → ℝ) (a : ℝ) (hs : ∑ i, A i = π)
    (h : ∀ i, A i - a ∈ Ioo 0 π) :
    ∑ i, L (A i - a) ≤ 3 * L (π / 3 - a) := by
  let u : I → ℝ := fun _ => 1/3
  let p : I → ℝ := fun i => A i - a
  have hp : ∀ i ∈ Finset.univ, p i ∈ Icc 0 π := fun i _ => ⟨(h i).1.le, (h i).2.le⟩
  have hu : ∑ i, u i = 1 := by norm_num [u, Fin.sum_univ_three]
  have hu0 : ∀ i ∈ Finset.univ, 0 ≤ u i := by intros; norm_num [u]
  have hj := strictConcaveOn_sin_Icc.concaveOn.le_map_sum hu0 hu hp
  have hl := strictConcaveOn_log_Ioi.concaveOn.le_map_sum hu0 hu
    (p := fun i => sin (p i)) (fun i _ => sin_pos_of_pos_of_lt_pi (h i).1 (h i).2)
  have hm : ∑ i, u i • p i = π / 3 - a := by
    simp [Fin.sum_univ_three, u, p] at hs ⊢
    linarith
  rw [hm] at hj
  have hpos : 0 < ∑ i, u i • sin (p i) := by
    apply Finset.sum_pos
    · exact fun i _ => mul_pos (by norm_num [u]) (sin_pos_of_pos_of_lt_pi (h i).1 (h i).2)
    · exact Finset.univ_nonempty
  have hh := hl.trans (log_le_log hpos hj)
  simp [u, p, Fin.sum_univ_three, L] at hh ⊢
  linarith

/-- Sufficient alternative for the assignment: a full corner, or a log-sine product bound. -/
def Good (A b : I → ℝ) : Prop :=
  (∃ i, A i ≤ b i) ∨
    (∀ i, b i < A i) ∧ ∑ i, L (A i - b i) ≤ ∑ i, L (b i)

private lemma assignments (cert : ComputationalLemma) (A a : I → ℝ)
    (hs : ∑ i, A i = π) (hA : ∀ i, A i < π) (ha : ∀ j, 0 < a j)
    (ht : ∑ j, a j = 2 * π / 3) :
    ∃ σ : Equiv.Perm I, Good A (a ∘ σ) := by
  classical
  obtain ⟨r, hr, hc⟩ := cert
  let row k := Equiv.ofBijective (r k) (hr k)
  by_cases tiny : ∃ i j, A i ≤ a j
  · obtain ⟨i,j,h⟩ := tiny
    obtain ⟨k,hk⟩ := (hc i).surjective j
    refine ⟨row k, Or.inl ⟨i, ?_⟩⟩
    change A i ≤ a (r k i)
    change r k i = j at hk
    rwa [hk]
  push Not at tiny
  have bound (j) : a j < π / 3 := by
    simp [Fin.sum_univ_three] at hs
    linarith [tiny 0 j, tiny 1 j, tiny 2 j]
  have other (j : I) : L (π / 3 - a j) ≤ L (a (j+1)) := by
    apply log_le_log (sin_pos_of_pos_of_lt_pi (by linarith [bound j]) (by linarith [ha j, pi_pos]))
    apply sin_le_sin_of_le_of_le_pi_div_two (by linarith [bound j, pi_pos])
      (by linarith [bound (j+1), pi_pos])
    simp only [Fin.sum_univ_three] at ht
    fin_cases j
    · change π / 3 - a 0 ≤ a 1
      linarith [bound 2]
    · change π / 3 - a 1 ≤ a 2
      linarith [bound 0]
    · change π / 3 - a 2 ≤ a 0
      linarith [bound 1]
  have H (j : I) := (jensen A (a j) hs (fun i =>
    ⟨sub_pos.mpr (tiny i j), by linarith [hA i, ha j]⟩)).trans
      (mul_le_mul_of_nonneg_left (other j) (by norm_num : (0:ℝ) ≤ 3))
  have total := Finset.sum_le_sum (s := Finset.univ) (fun j _ => H j)
  have shift : ∑ j, L (a (j+1)) = ∑ j, L (a j) :=
    Equiv.sum_comp (Equiv.addRight (1:I)) (fun j => L (a j))
  rw [← Finset.mul_sum, shift] at total
  by_contra! fail
  have bad (k : I) : (∑ j, L (a j)) < ∑ i, L (A i - a (r k i)) := by
    by_contra! hok
    apply fail (row k)
    right
    refine ⟨fun i => tiny i _, ?_⟩
    change ∑ i, L (A i - a (r k i)) ≤ ∑ i, L (a (row k i))
    rwa [Equiv.sum_comp (row k) (fun j => L (a j))]
  have blow := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty (fun k _ => bad k)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at blow
  rw [Finset.sum_comm] at blow total
  have col (i : I) : ∑ k, L (A i - a (r k i)) = ∑ j, L (A i - a j) :=
    Equiv.sum_comp (Equiv.ofBijective _ (hc i)) (fun j => L (A i - a j))
  simp_rw [col] at blow
  linarith

private def side (A B x : ℂ) : ℝ :=
  (B.re - A.re) * (x.im - A.im) - (B.im - A.im) * (x.re - A.re)

private def orientation (A B C : ℂ) : ℝ := if 0 ≤ side A B C then 1 else -1

/-- Closed wedge based at A, starting along AB on the C side of the line AB. -/
def edgeLight (A B C : ℂ) (a : ℝ) : Set ℂ :=
  {x | x = A ∨ 0 ≤ orientation A B C * side A B x ∧ ∠ B A x ≤ a}

private lemma inside_side {A B C x : ℂ} (hx : x ∈ convexHull ℝ {A,B,C}) :
    0 ≤ orientation A B C * side A B x := by
  let S := {y | 0 ≤ orientation A B C * side A B y}
  have hc : Convex ℝ S := by
    intro y hy z hz u v hu hv huv
    change 0 ≤ orientation A B C * side A B (u • y + v • z)
    have he : side A B (u • y + v • z) = u * side A B y + v * side A B z := by
      simp [side, Complex.add_re, Complex.add_im, Complex.real_smul]
      linear_combination ((B.im - A.im) * (-A.re) + (B.re - A.re) * A.im) * huv
    rw [he]
    change 0 ≤ orientation A B C * side A B y at hy
    change 0 ≤ orientation A B C * side A B z at hz
    nlinarith only [mul_nonneg hu hy, mul_nonneg hv hz]
  apply convexHull_min (t := S) _ hc hx
  rintro y (rfl | rfl | hy)
  · simp [S, side]
  · simp [S, side, mul_comm]
  · change 0 ≤ orientation A B C * side A B y
    rw [show y = C from hy]
    unfold orientation
    split <;> simp_all
    linarith

private lemma split_angle {A B C x : ℂ} (hx : x ∈ convexHull ℝ {A,B,C})
    (hxA : x ≠ A) (hAB : A ≠ B) (hAC : A ≠ C) :
    ∠ B A x + ∠ x A C = ∠ B A C := by
  rw [convexHull_insert (insert_nonempty _ _), convexHull_pair, convexJoin_singleton_left] at hx
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hx
  have hbet := mem_segment_iff_wbtw.mp hxy
  rw [hbet.angle_eq_right B hxA, hbet.angle_eq_left C hxA]
  exact angle_add_of_ne_of_ne hAB hAC (mem_segment_iff_wbtw.mp hy)

private lemma vertices (V : I → ℂ) (i : I) :
    {V i, V (i+1), V (i+2)} = range V := by
  ext x
  constructor
  · rintro (rfl | rfl | h)
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, (Set.mem_singleton_iff.mp h).symm⟩
  · rintro ⟨j,rfl⟩
    fin_cases i <;> fin_cases j <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inr rfl)

private lemma log_ratio {A b t : ℝ} (hA : A < π) (hb : 0 < b) (hbt : b < t)
    (ht : t < A) : L b + L (A-t) < L t + L (A-b) := by
  have h₁ := sin_pos_of_pos_of_lt_pi hb (by linarith : b < π)
  have h₂ := sin_pos_of_pos_of_lt_pi (by linarith : 0 < A-t) (by linarith : A-t < π)
  have h₃ := sin_pos_of_pos_of_lt_pi (by linarith : 0 < t) (by linarith : t < π)
  have h₄ := sin_pos_of_pos_of_lt_pi (by linarith : 0 < A-b) (by linarith : A-b < π)
  unfold L
  rw [← log_mul h₁.ne' h₂.ne', ← log_mul h₃.ne' h₄.ne']
  apply log_lt_log (mul_pos h₁ h₂)
  have h := mul_pos (sin_pos_of_pos_of_lt_pi (by linarith : 0 < A) hA)
    (sin_pos_of_pos_of_lt_pi (by linarith : 0 < t-b) (by linarith : t-b < π))
  simp only [sin_sub] at h ⊢
  linarith only [show sin A * (sin t * cos b - cos t * sin b) =
    sin t * (sin A * cos b - cos A * sin b) - sin b * (sin A * cos t - cos A * sin t) by ring, h]

/-- The three predetermined edge directions suffice, up to a permutation of the apertures. -/
def TriangleTheorem : Prop :=
  ∀ (V : I → ℂ), ¬ Collinear ℝ (range V) → ∀ a : I → ℝ,
    (∀ i, 0 < a i) → ∑ i, a i = 2 * π / 3 →
    ∃ σ : Equiv.Perm I, convexHull ℝ (range V) ⊆
      ⋃ i, edgeLight (V i) (V (i+1)) (V (i+2)) (a (σ i))

theorem mainReduction (cert : ComputationalLemma) : TriangleTheorem := by
  intro V nd a ha ht
  let A i := ∠ (V (i+1)) (V i) (V (i+2))
  have hnd (i : I) : ¬ Collinear ℝ {V (i+1), V i, V (i+2)} := by
    rwa [Set.insert_comm, vertices]
  have hAB i := ne₁₂_of_not_collinear (hnd i)
  have hAC i := ne₂₃_of_not_collinear (hnd i)
  have hA i : A i < π := angle_lt_pi_of_not_collinear (hnd i)
  have hs : ∑ i, A i = π := by
    rw [Fin.sum_univ_three]
    change ∠ (V 1) (V 0) (V 2) + ∠ (V 2) (V 1) (V 0) + ∠ (V 0) (V 2) (V 1) = π
    have h := angle_add_angle_add_angle_eq_pi (V 2) (show V 0 ≠ V 1 from (hAB 0).symm)
    linarith only [h]
  obtain ⟨σ, good⟩ := assignments cert A a hs hA ha ht
  refine ⟨σ, ?_⟩
  intro x hx
  by_contra dark
  have hit (i : I) : x ∉ edgeLight (V i) (V (i+1)) (V (i+2)) (a (σ i)) :=
    fun h => dark (Set.mem_iUnion.mpr ⟨i,h⟩)
  have hxV (i : I) : x ≠ V i := fun h => hit i (Or.inl h)
  have hull (i : I) : x ∈ convexHull ℝ {V i, V (i+1), V (i+2)} := by rwa [vertices]
  let t i := ∠ (V (i+1)) (V i) x
  let b i := a (σ i)
  have outside i : b i < t i :=
    lt_of_not_ge fun h => hit i (Or.inr ⟨inside_side (hull i), h⟩)
  have split (i : I) : ∠ x (V i) (V (i+2)) = A i - t i :=
    eq_sub_of_add_eq' (split_angle (hull i) (hxV i) (hAB i).symm (hAC i))
  have leA i : t i ≤ A i := by linarith [split i, angle_nonneg x (V i) (V (i+2))]
  rcases good with ⟨i,full⟩ | ⟨_, prodBound⟩
  · exact (outside i).not_ge ((leA i).trans full)
  change ∑ i, L (A i - b i) ≤ ∑ i, L (b i) at prodBound
  let d i := dist (V i) x
  have dpos i : 0 < d i := dist_pos.mpr (hxV i).symm
  have tpos i : 0 < sin (t i) :=
    sin_pos_of_pos_of_lt_pi ((ha _).trans (outside i)) ((leA i).trans_lt (hA i))
  have law (i : I) : sin (t i) * d i = sin (A (i+1) - t (i+1)) * d (i+1) := by
    have cycle : (i+1)+2 = i := by fin_cases i <;> decide
    rw [← split, cycle]
    exact law_sin (V (i+1)) (V i) x |>.trans (by rw [dist_comm x])
  have residual (i : I) : 0 < sin (A (i+1) - t (i+1)) := by
    have h := (law i) ▸ mul_pos (tpos i) (dpos i)
    exact pos_of_mul_pos_left h (dpos _).le
  have strictA (j : I) : t j < A j := by
    apply lt_of_le_of_ne (leA j)
    intro he
    have h := residual (j+2)
    have cycle : j+2+1 = j := by fin_cases j <;> decide
    rw [cycle, he, sub_self, sin_zero] at h
    exact (lt_irrefl _ h)
  have logs (i : I) : L (t i) + log (d i) = L (A (i+1) - t (i+1)) + log (d (i+1)) := by
    unfold L
    rw [← log_mul (tpos i).ne' (dpos i).ne', law, log_mul (residual i).ne' (dpos _).ne']
  have sumlaw := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => logs i)
  have perm (f : I → ℝ) : ∑ i, f (i+1) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight 1) f
  rw [perm (fun i => L (A i - t i) + log (d i))] at sumlaw
  simp only [Finset.sum_add_distrib] at sumlaw
  have ltSum := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
    (fun i _ => log_ratio (hA i) (ha _) (outside i) (strictA i))
  simp only [Finset.sum_add_distrib] at ltSum
  linarith

theorem three_lights_triangle : TriangleTheorem := mainReduction certificate

#print axioms certificate
#print axioms mainReduction
#print axioms three_lights_triangle

def cartesian (z : ℂ) : ℝ × ℝ := (z.re, z.im)

/-- Start angle in the Cartesian convention, including for a clockwise input ordering. -/
private def aim (A B C : ℂ) (a : ℝ) : ℝ :=
  if 0 ≤ side A B C then (B-A).arg else (B-A).arg - a

private lemma polar_sum (u z : ℂ) :
    (u*z).re = (‖u‖ * ‖z‖) * cos (u.arg + z.arg) ∧
    (u*z).im = (‖u‖ * ‖z‖) * sin (u.arg + z.arg) := by
  constructor
  · rw [Complex.mul_re, cos_add]
    conv_lhs =>
      rw [← Complex.norm_mul_cos_arg u, ← Complex.norm_mul_cos_arg z,
        ← Complex.norm_mul_sin_arg u, ← Complex.norm_mul_sin_arg z]
    ring
  · rw [Complex.mul_im, sin_add]
    conv_lhs =>
      rw [← Complex.norm_mul_cos_arg u, ← Complex.norm_mul_cos_arg z,
        ← Complex.norm_mul_sin_arg u, ← Complex.norm_mul_sin_arg z]
    ring

private lemma in_polar_light {A B C x : ℂ} {a : ℝ} (hAB : B ≠ A) (ha : 0 ≤ a)
    (hπ : a < π) (hx : x ∈ edgeLight A B C a) :
    cartesian x ∈ XrayMath.Floodlights.floodlight (cartesian A) (aim A B C a) a := by
  by_cases same : x = A
  · subst x
    exact ⟨0, aim A B C a, le_rfl, le_rfl, by linarith, by simp [cartesian]⟩
  obtain ⟨hside, hang⟩ := hx.resolve_left same
  let u := B-A
  let z := (x-A)/u
  have hu : u ≠ 0 := sub_ne_zero.mpr hAB
  have hz : x-A ≠ 0 := sub_ne_zero.mpr same
  have harg : |z.arg| ≤ a := by
    rw [angle_comm] at hang
    change InnerProductGeometry.angle (x-A) u ≤ a at hang
    rwa [Complex.angle_eq_abs_arg hz hu] at hang
  have him : z.im = side A B x / Complex.normSq u := by
    simp [z, u, Complex.div_im, side]
    ring
  have hsq := Complex.normSq_pos.mpr hu
  have har : aim A B C a ≤ u.arg + z.arg ∧ u.arg + z.arg ≤ aim A B C a + a := by
    unfold orientation at hside
    unfold aim
    split_ifs at hside ⊢ with h
    · have hpos : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr (by
        rw [him]; exact div_nonneg (by simpa using hside) hsq.le)
      change u.arg ≤ _ ∧ _ ≤ u.arg + a
      constructor <;> linarith [(abs_le.mp harg).2]
    · have hneg : z.im ≤ 0 := by
        rw [him]; exact div_nonpos_of_nonpos_of_nonneg (by simpa using hside) hsq.le
      have hn : z.arg ≤ 0 := by
        by_contra! hp
        have hh := sin_pos_of_pos_of_lt_pi hp (lt_of_le_of_lt (abs_le.mp harg).2 hπ)
        have he := Complex.norm_mul_sin_arg z
        have hnz : z ≠ 0 := div_ne_zero hz hu
        linarith only [he, mul_pos (norm_pos_iff.mpr hnz) hh, hneg]
      change u.arg - a ≤ _ ∧ _ ≤ u.arg - a + a
      constructor <;> linarith [(abs_le.mp harg).1]
  refine ⟨‖u‖ * ‖z‖, u.arg + z.arg, by positivity, har.1, har.2, ?_⟩
  have he : x = A + u*z := by dsimp [z]; field_simp; ring
  obtain ⟨hr, hi⟩ := polar_sum u z
  apply Prod.ext
  · change x.re = _
    nth_rw 1 [he]
    simp only [Complex.add_re, hr, cartesian]
  · change x.im = _
    nth_rw 1 [he]
    simp only [Complex.add_im, hi, cartesian]

/-- Source statement, in the polar-coordinate floodlight convention of the pentagon result. -/
theorem prescribed_floodlights (V : I → ℂ) (nd : ¬ Collinear ℝ (range V))
    (a : I → ℝ) (ha : ∀ i, 0 < a i) (ht : 2 * π / 3 ≤ ∑ i, a i) :
    ∃ (σ : Equiv.Perm I) (θ : I → ℝ), ∀ x ∈ convexHull ℝ (range V),
      ∃ i, cartesian x ∈ XrayMath.Floodlights.floodlight (cartesian (V i)) (θ i) (a (σ i)) := by
  let s := ∑ i, a i
  let b i := (2 * π / 3 / s) * a i
  have hs : 0 < s := lt_of_lt_of_le (by positivity) ht
  have hb i : 0 < b i := mul_pos (div_pos (by positivity) hs) (ha i)
  have hsum : ∑ i, b i = 2 * π / 3 := by
    dsimp [b]
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ hs.ne'
  have hba i : b i ≤ a i :=
    mul_le_of_le_one_left (ha i).le ((div_le_one hs).mpr ht)
  have hπ i : b i < π := by
    have h := Finset.single_le_sum (f := b) (fun j _ => (hb j).le) (Finset.mem_univ i)
    linarith [pi_pos]
  obtain ⟨σ, cov⟩ := three_lights_triangle V nd b hb hsum
  refine ⟨σ, fun i => aim (V i) (V (i+1)) (V (i+2)) (b (σ i)), ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cov hx)
  have hnd : ¬ Collinear ℝ {V i, V (i+1), V (i+2)} := by rwa [vertices]
  obtain ⟨r, φ, hr, hlo, hhi, he⟩ :=
    in_polar_light (ne₁₂_of_not_collinear hnd).symm (hb _).le (hπ _) hi
  exact ⟨i, r, φ, hr, hlo, hhi.trans (add_le_add (le_refl _) (hba (σ i))), he⟩

#print axioms prescribed_floodlights

end
end TriangleLights
