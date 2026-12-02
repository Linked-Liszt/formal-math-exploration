import XrayMath.Floodlights.Sound

/-!
# Reduction to normalised pentagons

Lean version of `results/five-floodlights/PROOF-f1.md`, Lemmas 1.1 and 1.2: relabelling the
vertices cyclically, applying the similarity that takes a longest edge to the segment from
`(0,0)` to `(1,0)`, and if necessary reflecting, turns every convex pentagon into a normalised one,
and illumination is carried back.
-/

open Real Set

namespace XrayMath.Floodlights

/-! ### Cyclic relabelling -/

theorem convexPentagon_shift {V : Fin 5 → ℝ × ℝ} (hV : ConvexPentagon V) (c : Fin 5) :
    ConvexPentagon (fun i => V (i + c)) := by
  intro i j k h1 h2
  have e1 : (j + c) - (i + c) = j - i := by abel
  have e2 : (k + c) - (i + c) = k - i := by abel
  exact hV (i + c) (j + c) (k + c) (by rw [e1]; exact h1) (by rw [e1, e2]; exact h2)

theorem illuminable_shift {V : Fin 5 → ℝ × ℝ} {α : ℝ} (c : Fin 5)
    (h : Illuminable (fun i => V (i + c)) α) : Illuminable V α := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨fun i => θ (i - c), fun x hx => ?_⟩
  have hr : range (fun i => V (i + c)) = range V := by
    ext y; constructor
    · rintro ⟨i, rfl⟩; exact ⟨i + c, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i - c, by simp⟩
  rw [← hr] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hθ hx)
  refine mem_iUnion.mpr ⟨i + c, ?_⟩
  show x ∈ floodlight (V (i + c)) (θ (i + c - c)) α
  have e : i + c - c = i := by abel
  rw [e]; exact hi

/-! ### Similarity -/

/-- The orientation-preserving similarity that takes `P` to `(0,0)` and `P + d` to `(1,0)`. -/
noncomputable def simMap (P d x : ℝ × ℝ) : ℝ × ℝ :=
  ((d.1 * (x.1 - P.1) + d.2 * (x.2 - P.2)) / (d.1 ^ 2 + d.2 ^ 2),
   (d.1 * (x.2 - P.2) - d.2 * (x.1 - P.1)) / (d.1 ^ 2 + d.2 ^ 2))

theorem simMap_cross (P d a b c : ℝ × ℝ) (hn : 0 < d.1 ^ 2 + d.2 ^ 2) :
    cross (simMap P d a - simMap P d b) (simMap P d c - simMap P d b)
      = cross (a - b) (c - b) / (d.1 ^ 2 + d.2 ^ 2) := by
  simp only [simMap, cross, Prod.fst_sub, Prod.snd_sub]
  field_simp
  ring

theorem simMap_dot (P d a b : ℝ × ℝ) (hn : 0 < d.1 ^ 2 + d.2 ^ 2) :
    dot (simMap P d a - simMap P d b) (simMap P d a - simMap P d b)
      = dot (a - b) (a - b) / (d.1 ^ 2 + d.2 ^ 2) := by
  simp only [simMap, dot, Prod.fst_sub, Prod.snd_sub]
  field_simp
  ring

theorem convexPentagon_sim {V : Fin 5 → ℝ × ℝ} (hV : ConvexPentagon V) (P d : ℝ × ℝ)
    (hn : 0 < d.1 ^ 2 + d.2 ^ 2) : ConvexPentagon (fun i => simMap P d (V i)) := by
  intro i j k h1 h2
  show 0 < cross (simMap P d (V j) - simMap P d (V i)) (simMap P d (V k) - simMap P d (V i))
  rw [simMap_cross P d _ _ _ hn]
  exact div_pos (hV i j k h1 h2) hn

theorem simMap_affine (P d y z : ℝ × ℝ) (a : ℝ) :
    simMap P d (a • y + (1 - a) • z) = a • simMap P d y + (1 - a) • simMap P d z := by
  ext
  · simp only [simMap, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  · simp only [simMap, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- An affine map sends the hull of the vertices into the hull of their images. -/
theorem hull_map {V : Fin 5 → ℝ × ℝ} (f : ℝ × ℝ → ℝ × ℝ)
    (hf : ∀ (y z : ℝ × ℝ) (a : ℝ), f (a • y + (1 - a) • z) = a • f y + (1 - a) • f z)
    {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ (range V)) :
    f x ∈ convexHull ℝ (range (fun i => f (V i))) := by
  have hconv : Convex ℝ {y : ℝ × ℝ | f y ∈ convexHull ℝ (range (fun i => f (V i)))} := by
    intro y hy z hz a b ha hb hab
    have hb' : b = 1 - a := by linarith
    subst hb'
    show f (a • y + (1 - a) • z) ∈ convexHull ℝ (range (fun i => f (V i)))
    rw [hf]
    exact convex_convexHull ℝ _ hy hz ha hb hab
  exact convexHull_min (by rintro _ ⟨i, rfl⟩; exact subset_convexHull ℝ _ ⟨i, rfl⟩) hconv hx

theorem illuminable_of_sim {V : Fin 5 → ℝ × ℝ} {α : ℝ} (P d : ℝ × ℝ)
    (hn : 0 < d.1 ^ 2 + d.2 ^ 2) (h : Illuminable (fun i => simMap P d (V i)) α) :
    Illuminable V α := by
  obtain ⟨θ, hθ⟩ := h
  set n := d.1 ^ 2 + d.2 ^ 2 with hndef
  set rd := √n with hrd
  have hrd0 : 0 < rd := sqrt_pos.mpr hn
  have hrd2 : rd ^ 2 = n := sq_sqrt hn.le
  obtain ⟨ψ, hcψ, hsψ⟩ := exists_angle (c := d.1 / rd) (s := d.2 / rd) (by
    field_simp; rw [hrd2])
  refine ⟨fun i => θ i + ψ, fun x hx => ?_⟩
  have hfx := hull_map (simMap P d) (simMap_affine P d) hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hθ hfx)
  obtain ⟨r, φ, hr, h1, h2, heq⟩ := hi
  refine mem_iUnion.mpr ⟨i, r * rd, φ + ψ, by positivity, by linarith, by linarith, ?_⟩
  have E1 := congrArg Prod.fst heq
  have E2 := congrArg Prod.snd heq
  simp only [simMap] at E1 E2
  rw [← hndef] at E1 E2
  have hne : n ≠ 0 := ne_of_gt hn
  have F1 : d.1 * (x.1 - (V i).1) + d.2 * (x.2 - (V i).2) = n * (r * cos φ) := by
    field_simp at E1; linarith
  have F2 : d.1 * (x.2 - (V i).2) - d.2 * (x.1 - (V i).1) = n * (r * sin φ) := by
    field_simp at E2; linarith
  have hd1 : d.1 = rd * cos ψ := by rw [hcψ]; field_simp
  have hd2 : d.2 = rd * sin ψ := by rw [hsψ]; field_simp
  have G1 : n * (x.1 - (V i).1) = n * (r * (d.1 * cos φ - d.2 * sin φ)) := by
    have : n * (x.1 - (V i).1) = d.1 * (d.1 * (x.1 - (V i).1) + d.2 * (x.2 - (V i).2))
        - d.2 * (d.1 * (x.2 - (V i).2) - d.2 * (x.1 - (V i).1)) := by rw [hndef]; ring
    rw [this, F1, F2]; ring
  have G2 : n * (x.2 - (V i).2) = n * (r * (d.2 * cos φ + d.1 * sin φ)) := by
    have : n * (x.2 - (V i).2) = d.2 * (d.1 * (x.1 - (V i).1) + d.2 * (x.2 - (V i).2))
        + d.1 * (d.1 * (x.2 - (V i).2) - d.2 * (x.1 - (V i).1)) := by rw [hndef]; ring
    rw [this, F1, F2]; ring
  have K1 := mul_left_cancel₀ hne G1
  have K2 := mul_left_cancel₀ hne G2
  ext
  · show x.1 = (V i).1 + r * rd * cos (φ + ψ)
    rw [cos_add]
    have : x.1 = (V i).1 + r * (d.1 * cos φ - d.2 * sin φ) := by linarith
    rw [this, hd1, hd2]; ring
  · show x.2 = (V i).2 + r * rd * sin (φ + ψ)
    rw [sin_add]
    have : x.2 = (V i).2 + r * (d.2 * cos φ + d.1 * sin φ) := by linarith
    rw [this, hd1, hd2]; ring

/-! ### Reflection -/

/-- The reflection `(x, y) ↦ (1 - x, y)`, which exchanges `(0,0)` and `(1,0)`. -/
def reflMap (x : ℝ × ℝ) : ℝ × ℝ := (1 - x.1, x.2)

theorem reflMap_cross (a b c : ℝ × ℝ) :
    cross (reflMap a - reflMap b) (reflMap c - reflMap b) = cross (c - b) (a - b) := by
  simp only [reflMap, cross, Prod.fst_sub, Prod.snd_sub]; ring

theorem reflMap_dot (a b : ℝ × ℝ) :
    dot (reflMap a - reflMap b) (reflMap a - reflMap b) = dot (b - a) (b - a) := by
  simp only [reflMap, dot, Prod.fst_sub, Prod.snd_sub]; ring

theorem reflMap_affine (y z : ℝ × ℝ) (a : ℝ) :
    reflMap (a • y + (1 - a) • z) = a • reflMap y + (1 - a) • reflMap z := by
  ext
  · simp only [reflMap, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  · simp only [reflMap, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]

theorem convexPentagon_refl {V : Fin 5 → ℝ × ℝ} (hV : ConvexPentagon V) :
    ConvexPentagon (fun i => reflMap (V (1 - i))) := by
  intro i j k h1 h2
  show 0 < cross (reflMap (V (1 - j)) - reflMap (V (1 - i))) (reflMap (V (1 - k)) - reflMap (V (1 - i)))
  rw [reflMap_cross]
  exact hV (1 - i) (1 - k) (1 - j)
    (by revert h1 h2; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide)
    (by revert h1 h2; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide)

theorem illuminable_of_refl {V : Fin 5 → ℝ × ℝ} {α : ℝ}
    (h : Illuminable (fun i => reflMap (V (1 - i))) α) : Illuminable V α := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨fun m => π - θ (1 - m) - α, fun x hx => ?_⟩
  have hr : range (fun i => reflMap (V (1 - i))) = range (fun i => reflMap (V i)) := by
    ext y; constructor
    · rintro ⟨i, rfl⟩; exact ⟨1 - i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨1 - i, by simp⟩
  have hfx := hull_map reflMap reflMap_affine hx
  rw [← hr] at hfx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hθ hfx)
  obtain ⟨r, φ, hr0, h1, h2, heq⟩ := hi
  have E1 := congrArg Prod.fst heq
  have E2 := congrArg Prod.snd heq
  simp only [reflMap] at E1 E2
  refine mem_iUnion.mpr ⟨1 - i, r, π - φ, hr0, ?_, ?_, ?_⟩
  · show π - θ (1 - (1 - i)) - α ≤ π - φ
    have e : (1 - (1 - i) : Fin 5) = i := by abel
    rw [e]; linarith
  · show π - φ ≤ π - θ (1 - (1 - i)) - α + α
    have e : (1 - (1 - i) : Fin 5) = i := by abel
    rw [e]; linarith
  · ext
    · show x.1 = (V (1 - i)).1 + r * cos (π - φ)
      rw [cos_pi_sub]; linarith
    · show x.2 = (V (1 - i)).2 + r * sin (π - φ)
      rw [sin_pi_sub]; linarith

/-! ### The reduction -/

/-- Lemmas 1.1 and 1.2: it is enough to illuminate the normalised pentagons. -/
theorem normalisation_reduction : NormalisationReduction := by
  intro hN V hV
  -- a longest edge
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun m : Fin 5 => dot (V (m + 1) - V m) (V (m + 1) - V m)) ⟨0, Finset.mem_univ _⟩
  apply illuminable_shift i0
  have hV1 := convexPentagon_shift hV i0
  set V1 : Fin 5 → ℝ × ℝ := fun i => V (i + i0) with hV1def
  set P := V1 0 with hP
  set d := V1 1 - V1 0 with hd
  have hn : 0 < d.1 ^ 2 + d.2 ^ 2 := by
    have hc := hV1 0 1 2 (by decide) (by decide)
    by_contra h
    have h1 : d.1 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
    have h2 : d.2 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
    simp only [cross] at hc
    rw [← hd, h1, h2] at hc
    simp at hc
  apply illuminable_of_sim P d hn
  have hV2 := convexPentagon_sim hV1 P d hn
  set V2 : Fin 5 → ℝ × ℝ := fun i => simMap P d (V1 i) with hV2def
  have hdd : dot d d = d.1 ^ 2 + d.2 ^ 2 := by simp only [dot]; ring
  have h0 : V2 0 = (0, 0) := by
    show simMap P d (V1 0) = (0, 0)
    rw [← hP]; simp [simMap]
  have h1 : V2 1 = (1, 0) := by
    show simMap P d (V1 1) = (1, 0)
    have e1 : (V1 1).1 - P.1 = d.1 := by simp [hd, hP]
    have e2 : (V1 1).2 - P.2 = d.2 := by simp [hd, hP]
    simp only [simMap, e1, e2]
    ext
    · show (d.1 * d.1 + d.2 * d.2) / (d.1 ^ 2 + d.2 ^ 2) = 1
      rw [div_eq_one_iff_eq (ne_of_gt hn)]; ring
    · show (d.1 * d.2 - d.2 * d.1) / (d.1 ^ 2 + d.2 ^ 2) = 0
      have : d.1 * d.2 - d.2 * d.1 = 0 := by ring
      rw [this, zero_div]
  have hedge : ∀ m : Fin 5, dot (V2 (m + 1) - V2 m) (V2 (m + 1) - V2 m) ≤ 1 := by
    intro m
    show dot (simMap P d (V1 (m + 1)) - simMap P d (V1 m))
      (simMap P d (V1 (m + 1)) - simMap P d (V1 m)) ≤ 1
    rw [simMap_dot P d _ _ hn, div_le_one hn]
    have hm := hmax (m + i0) (Finset.mem_univ _)
    have e : m + i0 + 1 = m + 1 + i0 := by abel
    have e0 : (0 : Fin 5) + i0 = i0 := zero_add _
    have e1 : (1 : Fin 5) + i0 = i0 + 1 := add_comm _ _
    have hdn : d.1 ^ 2 + d.2 ^ 2 = dot (V (i0 + 1) - V i0) (V (i0 + 1) - V i0) := by
      rw [← hdd, hd, hV1def]
      simp only [e0, e1]
    rw [hdn]
    simp only [hV1def]
    rw [e] at hm
    exact hm
  by_cases hy : (V2 4).2 ≤ (V2 2).2
  · exact hN V2 ⟨hV2, h0, h1, hedge, hy⟩
  · apply illuminable_of_refl
    apply hN
    refine ⟨convexPentagon_refl hV2, ?_, ?_, ?_, ?_⟩
    · show reflMap (V2 (1 - 0)) = (0, 0)
      have e : (1 - 0 : Fin 5) = 1 := by decide
      rw [e, h1]; simp [reflMap]
    · show reflMap (V2 (1 - 1)) = (1, 0)
      have e : (1 - 1 : Fin 5) = 0 := by decide
      rw [e, h0]; simp [reflMap]
    · intro m
      show dot (reflMap (V2 (1 - (m + 1))) - reflMap (V2 (1 - m)))
        (reflMap (V2 (1 - (m + 1))) - reflMap (V2 (1 - m))) ≤ 1
      rw [reflMap_dot]
      have hm := hedge (1 - (m + 1))
      have e : (1 - (m + 1) + 1 : Fin 5) = 1 - m := by abel
      rw [e] at hm
      exact hm
    · show (reflMap (V2 (1 - 4))).2 ≤ (reflMap (V2 (1 - 2))).2
      have e4 : (1 - 4 : Fin 5) = 2 := by decide
      have e2 : (1 - 2 : Fin 5) = 4 := by decide
      rw [e4, e2]
      simp only [reflMap]
      exact le_of_lt (not_le.mp hy)

/-- **The reduction.**  If every normalised pentagon has one of the certificates (the computational
lemma), then every convex pentagon is illuminated by five vertex floodlights of aperture `π/5`. -/
theorem main_reduction : MainReduction :=
  fun hC => normalisation_reduction (fun V hV => certificate_sound V hV.1 (hC V hV))

end XrayMath.Floodlights
