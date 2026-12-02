import XrayMath.Floodlights.Light

open Real Set XrayMath.Floodlights

namespace HexagonLights

abbrev Pt := ℝ × ℝ

/-- A missed wedge violates at least one of its two closed half-planes. -/
def side (v a b x : Pt) (s : Bool) : ℝ :=
  if s then cross (x-v) (b-v) else cross (a-v) (x-v)

private theorem side_mix (v a b x y : Pt) (s : Bool) (p q : ℝ) (h : p+q=1) :
    side v a b (p • x + q • y) s = p * side v a b x s + q * side v a b y s := by
  have hq : q = 1-p := by linarith
  subst q
  cases s <;> simp [side,cross] <;> ring

def Weighted (v a b : Fin 6 → Pt) (s : Fin 6 → Bool) (w : Fin 6 → ℝ) (x : Pt) : ℝ :=
  ∑ i, w i * side (v i) (a i) (b i) x (s i)

/-- Sixty-four systems of affine inequalities. Each can have different weights. -/
def Certificate (v a b : Fin 6 → Pt) : Prop :=
  ∀ s : Fin 6 → Bool, ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧
    ∀ j, 0 ≤ Weighted v a b s w (v j)

theorem certificate_cover {v a b : Fin 6 → Pt} (h : Certificate v a b) :
    convexHull ℝ (range v) ⊆ ⋃ i, wedge (v i) (a i) (b i) := by
  intro x hx
  by_contra miss
  have bad (i : Fin 6) : ∃ s, side (v i) (a i) (b i) x s < 0 := by
    have hnot : x ∉ wedge (v i) (a i) (b i) := fun hm => miss (mem_iUnion.mpr ⟨i,hm⟩)
    by_cases hn : 0 ≤ cross (a i - v i) (x-v i)
    · exact ⟨true, lt_of_not_ge (fun hp => hnot ⟨hn,hp⟩)⟩
    · exact ⟨false, lt_of_not_ge hn⟩
  choose s hs using bad
  obtain ⟨w,hw,⟨k,hk⟩,hv⟩ := h s
  let H := Weighted v a b s w
  have hc : Convex ℝ {z : Pt | 0 ≤ H z} := by
    intro u hu y hy p q hp hq hpq
    change 0 ≤ H u at hu
    change 0 ≤ H y at hy
    change 0 ≤ H (p • u + q • y)
    have mix : H (p • u + q • y) = p * H u + q * H y := by
      simp only [H,Weighted,side_mix _ _ _ _ _ _ _ _ hpq,Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [mix]
    positivity
  have hx' : 0 ≤ H x := convexHull_min (by rintro _ ⟨j,rfl⟩; exact hv j) hc hx
  have hn : H x < 0 := Finset.sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) (hs i).le)
    ⟨k,Finset.mem_univ _,mul_neg_of_pos_of_neg hk (hs k)⟩
  linarith

theorem hexagon_lights {v a b : Fin 6 → Pt} (h : Certificate v a b)
    (angles : ∀ i, let u := a i - v i; let z := b i - v i
       0 < cross u z ∧ 0 < dot u z ∧ cross u z ≤ tan (π/6) * dot u z) :
    ∃ aim : Fin 6 → ℝ, convexHull ℝ (range v) ⊆ ⋃ i, floodlight (v i) (aim i) (π/6) := by
  have good (i : Fin 6) := wedge_subset_light (A:=v i) (a:=a i) (b:=b i)
    (α:=π/6) (by positivity) (by linarith [pi_pos]) le_rfl
    (angles i).1 (angles i).2.1 (angles i).2.2
  choose aim ha using good
  exact ⟨aim, fun x hx => by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (certificate_cover h hx)
    exact mem_iUnion.mpr ⟨i,ha i hi⟩⟩

/-- Coordinates in the unit equilateral basis. -/
noncomputable def oblique (u v : ℝ) : Pt := (u + v / 2, √3 * v / 2)

/-- The integer ray transformation used in every equiangular leaf really fits 30°. -/
theorem oblique_aperture (u v : ℝ) (hn : u ≠ 0 ∨ v ≠ 0) :
    let a := oblique u v
    let b := oblique (u-v) (u+2*v)
    0 < cross a b ∧ 0 < dot a b ∧ cross a b ≤ tan (π/6) * dot a b := by
  dsimp only
  have h3 : (√(3:ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < √(3:ℝ) := by positivity
  have hn' : 0 < u^2+u*v+v^2 := by
    rcases hn with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (u+2*v)]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (2*u+v)]
  have hc : cross (oblique u v) (oblique (u-v) (u+2*v)) =
      √3 / 2 * (u^2+u*v+v^2) := by unfold cross oblique; dsimp; ring
  have hd : dot (oblique u v) (oblique (u-v) (u+2*v)) =
      3 / 2 * (u^2+u*v+v^2) := by
    unfold dot oblique
    dsimp
    linear_combination (u*v/4+v^2/2)*h3
  rw [hc, hd, Real.tan_pi_div_six]
  refine ⟨mul_pos (by positivity) hn',mul_pos (by norm_num) hn',?_⟩
  apply le_of_eq
  field_simp [ne_of_gt hp]
  linear_combination (u^2+u*v+v^2)*h3

#print axioms oblique_aperture
#print axioms certificate_cover
#print axioms hexagon_lights

end HexagonLights
