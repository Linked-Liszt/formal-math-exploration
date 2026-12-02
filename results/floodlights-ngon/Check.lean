import XrayMath.Floodlights.Light

open Real Set XrayMath.Floodlights
namespace PolygonLights
noncomputable section

abbrev Point := ℝ × ℝ

/-- Height above the oriented edge at index i, multiplied by its length. -/
def height {I : Type*} (V : I → Point) (next : Equiv.Perm I) (i : I) (x : Point) : ℝ :=
  cross (V (next i) - V i) (x - V i)

/-- Endpoint of the second ray of an edge-aligned wedge. -/
def tip {I : Type*} (V : I → Point) (next : Equiv.Perm I) (t : I → ℝ) (i : I) : Point :=
  V (next i) + t i • (V (next.symm i) - V i)

theorem edge_product_cover {I : Type*} [Fintype I] [Nonempty I] (V : I → Point)
    (next : Equiv.Perm I) (t : I → ℝ) (ht : ∀ i, 0 < t i) (hp : 1 ≤ ∏ i, t i)
    (x : Point) (hx : ∀ i, 0 ≤ height V next i x) :
    ∃ i, x ∈ wedge (V i) (V (next i)) (tip V next t i) := by
  classical
  let H := fun i => height V next i x
  by_contra! miss
  have bad (i : I) : t i * H (next.symm i) < H i := by
    have hn := miss i
    have he : cross (x - V i) (tip V next t i - V i) = t i * H (next.symm i) - H i := by
      simp [tip, H, height, cross]
      ring
    exact lt_of_not_ge (fun h => hn ⟨hx i, by rw [he]; linarith⟩)
  have pos (i : I) : 0 < H i := lt_of_le_of_lt (mul_nonneg (ht i).le (hx _)) (bad i)
  have h := Finset.prod_lt_prod_of_nonempty₀ (s := Finset.univ)
    (fun i _ => mul_pos (ht i) (pos (next.symm i))) (fun i _ => bad i) Finset.univ_nonempty
  rw [Finset.prod_mul_distrib, Equiv.prod_comp next.symm H] at h
  exact (not_lt_of_ge (le_mul_of_one_le_left (Finset.prod_nonneg (fun i _ => (pos i).le)) hp)) h

/-- Acute aperture version using the project's closed polar floodlight definition. -/
theorem edge_product_lights {I : Type*} [Fintype I] [Nonempty I] (V : I → Point)
    (next : Equiv.Perm I) (t a : I → ℝ) (ht : ∀ i, 0 < t i) (hp : 1 ≤ ∏ i, t i)
    (ha : ∀ i, 0 < a i ∧ a i < π / 2)
    (hw : ∀ i, let e := V (next i) - V i
               let d := tip V next t i - V i
               0 < cross e d ∧ 0 < dot e d ∧ cross e d ≤ tan (a i) * dot e d) :
    ∃ aim : I → ℝ, {x | ∀ i, 0 ≤ height V next i x} ⊆ ⋃ i, floodlight (V i) (aim i) (a i) := by
  have light (i : I) := wedge_subset_light (A := V i) (a := V (next i)) (b := tip V next t i)
    (ha i).1 (ha i).2 le_rfl (hw i).1 (hw i).2.1 (hw i).2.2
  choose aim h using light
  refine ⟨aim, fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := edge_product_cover V next t ht hp x hx
  exact mem_iUnion.mpr ⟨i,h i hi⟩

#print axioms edge_product_cover
#print axioms edge_product_lights
end
end PolygonLights

namespace PolygonLights
noncomputable section
open Real Set

/-- Either ordering of two unequal lights at the ends of a diagonal. -/
def fits (a b x y : ℝ) : Prop := (x ≤ a ∧ y ≤ b) ∨ (x ≤ b ∧ y ≤ a)

/-- The two opposite rows have the same sum λ. If neither column can cover
its diagonal triangles, one of the adjacent corner pairs has low mean. -/
theorem diagonal_alternative (a b rowSum p₀ p₂ r₁ r₃ : ℝ)
    (hb : π / 4 ≤ b) (hab : b ≤ a) (hl : rowSum ≤ π / 2)
    (h₀ : p₀ + r₁ = rowSum) (h₂ : p₂ + r₃ = rowSum) :
    fits a b p₀ p₂ ∨ fits a b r₁ r₃ ∨
    p₀ + r₃ + (π - rowSum) < 3 * π / 2 - 2 * a ∨
    p₂ + r₁ + (π - rowSum) < 3 * π / 2 - 2 * a := by
  unfold fits
  grind

private def tilt (x : ℝ) := log (sin x) - x

private lemma tilt_deriv {x : ℝ} (hx : x ∈ Ioo 0 π) :
    HasDerivAt tilt (cos x / sin x - 1) x :=
  ((hasDerivAt_sin x).log (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne').sub (hasDerivAt_id x)

private lemma tilt_low : MonotoneOn tilt (Ioc 0 (π/4)) := by
  have sub : Ioc 0 (π/4) ⊆ Ioo 0 π := fun x hx => ⟨hx.1, by linarith [hx.2,pi_pos]⟩
  apply monotoneOn_of_deriv_nonneg (convex_Ioc ..)
  · exact fun x hx => (tilt_deriv (sub hx)).continuousAt.continuousWithinAt
  · exact fun x hx => (tilt_deriv (sub (interior_subset hx))).differentiableAt.differentiableWithinAt
  intro x hx
  have h := interior_subset hx
  rw [(tilt_deriv (sub h)).deriv]
  apply sub_nonneg.mpr
  apply (one_le_div (sin_pos_of_pos_of_lt_pi (sub h).1 (sub h).2)).mpr
  rw [← sin_pi_div_two_sub]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [h.1,pi_pos])
    (by linarith [h.1]) (by linarith [h.2])

private lemma tilt_high : AntitoneOn tilt (Ico (π/4) π) := by
  have sub : Ico (π/4) π ⊆ Ioo 0 π := fun x hx => ⟨by linarith [hx.1,pi_pos], hx.2⟩
  apply antitoneOn_of_deriv_nonpos (convex_Ico ..)
  · exact fun x hx => (tilt_deriv (sub hx)).continuousAt.continuousWithinAt
  · exact fun x hx => (tilt_deriv (sub (interior_subset hx))).differentiableAt.differentiableWithinAt
  intro x hx
  have h := interior_subset hx
  rw [(tilt_deriv (sub h)).deriv]
  apply sub_nonpos.mpr
  apply (div_le_one (sin_pos_of_pos_of_lt_pi (sub h).1 (sub h).2)).mpr
  by_cases ht : x ≤ π/2
  · rw [← sin_pi_div_two_sub]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) ht (by linarith [h.1])
  · exact (cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [h.2,pi_pos])).trans
      (sin_pos_of_pos_of_lt_pi (sub h).1 (sub h).2).le

/-- Four-width analytic inequality for the unbalanced branch, after taking
the two pair means L and π-L. -/
theorem spread_log_bound (a b c d L : ℝ) (hs : a+b+c+d = π)
    (hab : b ≤ a) (_hbc : c ≤ b) (_hcd : d ≤ c) (_hd : 0 < d)
    (hc : c < π/4) (had : a+d < π/2) (hl : L < 3*π/4 - a) (hal : a < L) :
    log (sin (L-a)) + log (sin (L-b)) +
    log (sin (π-L-c)) + log (sin (π-L-d)) ≤
    log (sin a) + log (sin b) + log (sin c) + log (sin d) := by
  have h₁ : tilt (L-a) ≤ tilt d := tilt_low (by constructor <;> linarith)
    (by constructor <;> linarith) (by linarith)
  have h₂ : tilt (L-b) ≤ tilt c := tilt_low (by constructor <;> linarith)
    (by constructor <;> linarith) (by linarith)
  have h₃ : tilt (π-L-c) ≤ tilt b := tilt_high (by constructor <;> linarith)
    (by constructor <;> linarith) (by linarith)
  have h₄ : tilt (π-L-d) ≤ tilt a := tilt_high (by constructor <;> linarith)
    (by constructor <;> linarith) (by linarith)
  unfold tilt at *
  linarith

#print axioms diagonal_alternative
#print axioms spread_log_bound
end
end PolygonLights

namespace VertexRayCertificate

abbrev IPoint := Int × Int
def corners : List IPoint :=
  [(11200,-4600),(2700,10400),(-10100,4400),(-10900,-2700),(-800,-12700)]
def targets : List IPoint :=
  [(10454,-3325),(-686,-11770),(1356,-1023),(3428,9058),(-10251,1820),
   (-569,-12243),(2529,10079),(10701,-4577),(-9748,4289),(-10659,-2798),
   (542,75),(782,-4096),(-596,8167),(-3442,-9111),(4466,-1646),
   (2425,8321),(684,-2193),(4215,1560),(-5196,-3381),(4348,-7506),
   (-3194,1947),(1130,968),(-5138,-3963)]

def sees (v w x : IPoint) (sign : Int) : Bool :=
  let ux := w.1-v.1
  let uy := w.2-v.2
  let zx := x.1-v.1
  let zy := x.2-v.2
  let c := 100000*sign*(ux*zy-uy*zx)
  decide (0 ≤ c ∧ c ≤ 72655*(ux*zx+uy*zy))

def masks (v : IPoint) : List Nat :=
  ((corners.filter (· != v)).flatMap fun w =>
    [(-1 : Int),1].map fun sign =>
      targets.foldr (fun x m => 2*m + (sees v w x sign).toNat) 0)

def everyAimMisses (full : Nat) : List (List Nat) → Nat → Bool
  | [], lit => lit != full
  | choices :: rest, lit => choices.all (fun m => everyAimMisses full rest (lit ||| m))

set_option maxHeartbeats 2500000 in
theorem all_vertex_ray_masks_miss :
    everyAimMisses (2^targets.length-1) (corners.map masks) 0 = true := by
  decide +kernel

#print axioms all_vertex_ray_masks_miss
end VertexRayCertificate

namespace PolygonLights

/-- Choose the two ears of the equiangular pentagon construction. -/
theorem five_edge_valley (l : Fin 5 → ℝ) :
    ∃ i : Fin 5, l (i+1) ≤ l i ∧ l (i+2) ≤ l (i+3) := by
  by_contra! h
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have h₄ := h 4
  norm_num at h₀ h₁ h₂ h₃ h₄
  grind

#print axioms five_edge_valley
end PolygonLights

namespace PolygonLights
open Set

/-- A planar cover with convex dark sets needs at most three of its lights. -/
theorem three_of_convex_dark {I : Type*} [Fintype I] [Nonempty I]
    (P : Set Point) (W : I → Set Point) (hc : ∀ i, Convex ℝ (P \ W i))
    (covers : ∀ x ∈ P, ∃ i, x ∈ W i) :
    ∃ s : Finset I, s.card ≤ 3 ∧ ∀ x ∈ P, ∃ i ∈ s, x ∈ W i := by
  classical
  by_contra! bad
  have h := Convex.helly_theorem' (𝕜 := ℝ) (s := Finset.univ) (F := fun i => P \ W i)
    (fun i _ => hc i) (by
      intro s _ hs
      have hcard : s.card ≤ 3 := by simpa [Point, Module.finrank_prod] using hs
      obtain ⟨x,hx,hn⟩ := bad s hcard
      exact ⟨x, by simpa using fun i hi => (show x ∈ P \ W i from ⟨hx,hn i hi⟩)⟩)
  obtain ⟨x,hx⟩ := h
  have hall : ∀ i, x ∈ P \ W i := by simpa using hx
  obtain ⟨i,hi⟩ := covers x (hall (Classical.arbitrary I)).1
  exact (hall i).2 hi

#print axioms three_of_convex_dark
end PolygonLights
