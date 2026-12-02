import XrayMath.Floodlights.Cover

/-!
# Wedges inside floodlights, and the two trivial certificates

Lean versions of `results/five-floodlights/PROOF-f1.md`, Lemma 2.1 (`wedge_subset_light`),
Lemma 4.1 (`illuminable_of_small_angle`), Lemma 4.2 (`illuminable_of_thin`), and the two numerical
facts `7265/10000 < tan (π/5)` and `2H/(1-H²) < tan (π/5)` for `H = 3249/10000`.
-/

open Real Set

namespace XrayMath.Floodlights

/-- A unit vector is `(cos θ, sin θ)` for some `θ`. -/
theorem exists_angle {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : ∃ θ : ℝ, cos θ = c ∧ sin θ = s := by
  have hc : |c| ≤ 1 := (sq_le_one_iff_abs_le_one c).mp (by nlinarith [sq_nonneg s])
  have hc1 : -1 ≤ c := (abs_le.mp hc).1
  have hc2 : c ≤ 1 := (abs_le.mp hc).2
  have hsq : 1 - c ^ 2 = s ^ 2 := by linarith
  by_cases hs : 0 ≤ s
  · refine ⟨arccos c, cos_arccos hc1 hc2, ?_⟩
    rw [sin_arccos, hsq, sqrt_sq hs]
  · have hs' : s < 0 := not_le.mp hs
    refine ⟨-arccos c, by rw [cos_neg]; exact cos_arccos hc1 hc2, ?_⟩
    rw [sin_neg, sin_arccos, hsq, sqrt_sq_eq_abs, abs_of_neg hs']
    ring

/-- Polar form of a vector in the open right half-plane, with angle `arctan (Y / X)`. -/
theorem polar_of_pos {X Y : ℝ} (hX : 0 < X) :
    X = √(X ^ 2 + Y ^ 2) * cos (arctan (Y / X)) ∧ Y = √(X ^ 2 + Y ^ 2) * sin (arctan (Y / X)) := by
  have hr0 : 0 < √(X ^ 2 + Y ^ 2) := sqrt_pos.mpr (by positivity)
  have hq : √(1 + (Y / X) ^ 2) = √(X ^ 2 + Y ^ 2) / X := by
    have e : 1 + (Y / X) ^ 2 = (X ^ 2 + Y ^ 2) / X ^ 2 := by field_simp
    rw [e, sqrt_div (by positivity), sqrt_sq hX.le]
  rw [cos_arctan, sin_arctan, hq]
  constructor
  · field_simp
  · field_simp

/-- Lemma 2.1: a proper wedge whose tangent is at most `T ≤ tan α` lies in a floodlight of
aperture `α` with the same apex. -/
theorem wedge_subset_light {A a b : ℝ × ℝ} {T α : ℝ} (hα0 : 0 < α) (hα : α < π / 2)
    (hT : T ≤ tan α) (hc : 0 < cross (a - A) (b - A)) (hd : 0 < dot (a - A) (b - A))
    (hTd : cross (a - A) (b - A) ≤ T * dot (a - A) (b - A)) :
    ∃ θ : ℝ, wedge A a b ⊆ floodlight A θ α := by
  set u := a - A with hu
  set w := b - A with hw
  have hn : 0 < u.1 ^ 2 + u.2 ^ 2 := by
    by_contra h
    have h1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    have h2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    simp only [dot, h1, h2] at hd
    linarith
  set ru := √(u.1 ^ 2 + u.2 ^ 2) with hru
  have hru0 : 0 < ru := sqrt_pos.mpr hn
  have hru2 : ru ^ 2 = u.1 ^ 2 + u.2 ^ 2 := sq_sqrt hn.le
  obtain ⟨θ, hcθ, hsθ⟩ := exists_angle (c := u.1 / ru) (s := u.2 / ru) (by
    field_simp; linarith)
  have hT0 : 0 < T := by
    by_contra h
    have h' : T ≤ 0 := not_lt.mp h
    nlinarith [mul_nonneg (neg_nonneg.mpr h') hd.le]
  refine ⟨θ, ?_⟩
  intro x hx
  obtain ⟨h1, h2⟩ := hx
  set z := x - A with hz
  -- coordinates of `z` in the frame `u / |u|`, `u⊥ / |u|`
  set X := dot z u / ru with hX
  set Y := cross u z / ru with hY
  have hY0 : 0 ≤ Y := div_nonneg h1 hru0.le
  have hCz : cross u w * dot z u
      = cross z w * (u.1 ^ 2 + u.2 ^ 2) + cross u z * dot u w := by
    simp only [cross, dot]; ring
  have hzu : 0 ≤ dot z u := by
    have h3 : 0 ≤ cross u w * dot z u := by
      rw [hCz]; exact add_nonneg (mul_nonneg h2 hn.le) (mul_nonneg h1 hd.le)
    by_contra hneg
    have hneg' : dot z u < 0 := not_le.mp hneg
    nlinarith [mul_neg_of_pos_of_neg hc hneg']
  have hX0 : 0 ≤ X := div_nonneg hzu hru0.le
  have hcz : cross u z ≤ T * dot z u := by
    have h3 : cross u w * cross u z ≤ T * (cross u w * dot z u) := by
      rw [hCz]
      nlinarith [mul_nonneg (mul_nonneg h2 hn.le) hT0.le, mul_le_mul_of_nonneg_left hTd h1]
    by_contra hneg
    have hneg' : T * dot z u < cross u z := not_le.mp hneg
    nlinarith [mul_lt_mul_of_pos_left hneg' hc]
  have hYX : Y ≤ T * X := by
    rw [hY, hX, div_le_iff₀ hru0]
    have : T * (dot z u / ru) * ru = T * dot z u := by field_simp
    rw [this]; exact hcz
  have hz1 : z.1 = X * (u.1 / ru) - Y * (u.2 / ru) := by
    rw [hX, hY]
    field_simp
    simp only [cross, dot]
    rw [hru2]; ring
  have hz2 : z.2 = X * (u.2 / ru) + Y * (u.1 / ru) := by
    rw [hX, hY]
    field_simp
    simp only [cross, dot]
    rw [hru2]; ring
  have hx1 : x.1 = A.1 + z.1 := by simp [hz]
  have hx2 : x.2 = A.2 + z.2 := by simp [hz]
  by_cases hX1 : X = 0
  · have hY1 : Y = 0 := by nlinarith
    refine ⟨0, θ, le_refl 0, le_refl θ, by linarith, ?_⟩
    ext
    · rw [hx1, hz1, hX1, hY1]; simp
    · rw [hx2, hz2, hX1, hY1]; simp
  · have hXp : 0 < X := lt_of_le_of_ne hX0 (Ne.symm hX1)
    obtain ⟨hpX, hpY⟩ := polar_of_pos (Y := Y) hXp
    set ψ := arctan (Y / X) with hψ
    set r := √(X ^ 2 + Y ^ 2) with hr
    have hψ0 : 0 ≤ ψ := by
      rw [hψ, ← arctan_zero]
      exact arctan_strictMono.monotone (div_nonneg hY0 hXp.le)
    have hψα : ψ ≤ α := by
      have h3 : Y / X ≤ tan α := le_trans ((div_le_iff₀ hXp).mpr hYX) hT
      calc ψ ≤ arctan (tan α) := arctan_strictMono.monotone h3
        _ = α := arctan_tan (by linarith [pi_pos]) hα
    refine ⟨r, θ + ψ, sqrt_nonneg _, by linarith, by linarith, ?_⟩
    ext
    · show x.1 = A.1 + r * cos (θ + ψ)
      rw [cos_add, hcθ, hsθ, hx1, hz1]
      linear_combination (u.1 / ru) * hpX - (u.2 / ru) * hpY
    · show x.2 = A.2 + r * sin (θ + ψ)
      rw [sin_add, hcθ, hsθ, hx2, hz2]
      linear_combination (u.2 / ru) * hpX + (u.1 / ru) * hpY

/-- If the pentagon is covered by five wedges, each inside a floodlight of aperture `α` at the
same vertex, it is illuminable with aperture `α`. -/
theorem illuminable_of_wedges {V : Fin 5 → ℝ × ℝ} {α : ℝ} (a b : Fin 5 → ℝ × ℝ)
    (hcov : convexHull ℝ (range V) ⊆ ⋃ i, wedge (V i) (a i) (b i))
    (hlight : ∀ i, ∃ θ : ℝ, wedge (V i) (a i) (b i) ⊆ floodlight (V i) θ α) :
    Illuminable V α := by
  choose θ hθ using hlight
  refine ⟨θ, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
  exact mem_iUnion.mpr ⟨i, hθ i hi⟩

/-- An affine function that is non-negative at the vertices is non-negative on the hull. -/
theorem hull_affine_nonneg {V : Fin 5 → ℝ × ℝ} {al be ga : ℝ}
    (h : ∀ k, 0 ≤ al * (V k).1 + be * (V k).2 + ga) {x : ℝ × ℝ}
    (hx : x ∈ convexHull ℝ (range V)) : 0 ≤ al * x.1 + be * x.2 + ga := by
  have hconv : Convex ℝ {y : ℝ × ℝ | 0 ≤ al * y.1 + be * y.2 + ga} := by
    intro y hy z hz a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hy hz ⊢
    have e : al * (a * y.1 + b * z.1) + be * (a * y.2 + b * z.2) + ga
        = a * (al * y.1 + be * y.2 + ga) + b * (al * z.1 + be * z.2 + ga) := by
      have h1 : ga = (a + b) * ga := by rw [hab]; ring
      nth_rewrite 1 [h1]; ring
    rw [e]; positivity
  exact convexHull_min (by rintro _ ⟨k, rfl⟩; exact h k) hconv hx

/-- Lemma 4.1: an interior angle with tangent at most `T ≤ tan α` gives one floodlight that
contains the pentagon. -/
theorem illuminable_of_small_angle {V : Fin 5 → ℝ × ℝ} (hV : ConvexPentagon V) {T α : ℝ}
    (hα0 : 0 < α) (hα : α < π / 2) (hT0 : 0 < T) (hT : T ≤ tan α)
    (h : SmallAngleCertificate V T) : Illuminable V α := by
  obtain ⟨i, hi⟩ := h
  have hc : 0 < cross (V (i + 1) - V i) (V (i - 1) - V i) :=
    hV i (i + 1) (i - 1) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have hd : 0 < dot (V (i + 1) - V i) (V (i - 1) - V i) := by
    by_contra hneg
    have : dot (V (i + 1) - V i) (V (i - 1) - V i) ≤ 0 := not_lt.mp hneg
    nlinarith [mul_nonneg hT0.le (neg_nonneg.mpr this)]
  obtain ⟨θ, hθ⟩ := wedge_subset_light hα0 hα hT hc hd hi
  refine ⟨fun _ => θ, fun x hx => mem_iUnion.mpr ⟨i, hθ ⟨?_, ?_⟩⟩⟩
  · exact edge_nonneg hV hx i
  · rw [cross_flip]
    have := edge_nonneg hV hx (i - 1)
    have e : (i - 1 + 1 : Fin 5) = i := by fin_cases i <;> decide
    rw [e] at this
    exact this

/-- Lemma 4.2: a pentagon that is thin about the line through two of its vertices is contained
in two floodlights at those vertices. -/
theorem illuminable_of_thin {V : Fin 5 → ℝ × ℝ} {H α : ℝ} (hα0 : 0 < α) (hα : α < π / 2)
    (hH0 : 0 < H) (hH1 : H < 1) (hH : 2 * H / (1 - H ^ 2) ≤ tan α)
    (h : ThinCertificate V H) : Illuminable V α := by
  obtain ⟨a, b, hD, hall⟩ := h
  have hab : a ≠ b := by
    rintro rfl
    simp [dot] at hD
  set d := V b - V a with hd
  set D := dot d d with hDdef
  -- the two axis wedges
  let pa1 : ℝ × ℝ := ((V a).1 + (d.1 + H * d.2), (V a).2 + (d.2 - H * d.1))
  let pa2 : ℝ × ℝ := ((V a).1 + (d.1 - H * d.2), (V a).2 + (d.2 + H * d.1))
  let pb1 : ℝ × ℝ := ((V b).1 + (-d.1 - H * d.2), (V b).2 + (-d.2 + H * d.1))
  let pb2 : ℝ × ℝ := ((V b).1 + (-d.1 + H * d.2), (V b).2 + (-d.2 - H * d.1))
  have hH2 : 0 < 1 - H ^ 2 := by nlinarith
  have hDd : D = d.1 ^ 2 + d.2 ^ 2 := by simp only [hDdef, dot]; ring
  have hla : ∃ θ : ℝ, wedge (V a) pa1 pa2 ⊆ floodlight (V a) θ α := by
    apply wedge_subset_light hα0 hα hH
    · have : cross (pa1 - V a) (pa2 - V a) = 2 * H * D := by
        simp only [pa1, pa2, cross, Prod.fst_sub, Prod.snd_sub, hDd]; ring
      rw [this]; positivity
    · have : dot (pa1 - V a) (pa2 - V a) = (1 - H ^ 2) * D := by
        simp only [pa1, pa2, dot, Prod.fst_sub, Prod.snd_sub, hDd]; ring
      rw [this]; positivity
    · have e1 : cross (pa1 - V a) (pa2 - V a) = 2 * H * D := by
        simp only [pa1, pa2, cross, Prod.fst_sub, Prod.snd_sub, hDd]; ring
      have e2 : dot (pa1 - V a) (pa2 - V a) = (1 - H ^ 2) * D := by
        simp only [pa1, pa2, dot, Prod.fst_sub, Prod.snd_sub, hDd]; ring
      rw [e1, e2]
      have : 2 * H / (1 - H ^ 2) * ((1 - H ^ 2) * D) = 2 * H * D := by field_simp
      rw [this]
  have hlb : ∃ θ : ℝ, wedge (V b) pb1 pb2 ⊆ floodlight (V b) θ α := by
    apply wedge_subset_light hα0 hα hH
    · have : cross (pb1 - V b) (pb2 - V b) = 2 * H * D := by
        simp only [pb1, pb2, cross, Prod.fst_sub, Prod.snd_sub, hDd]; ring
      rw [this]; positivity
    · have : dot (pb1 - V b) (pb2 - V b) = (1 - H ^ 2) * D := by
        simp only [pb1, pb2, dot, Prod.fst_sub, Prod.snd_sub, hDd]; ring
      rw [this]; positivity
    · have e1 : cross (pb1 - V b) (pb2 - V b) = 2 * H * D := by
        simp only [pb1, pb2, cross, Prod.fst_sub, Prod.snd_sub, hDd]; ring
      have e2 : dot (pb1 - V b) (pb2 - V b) = (1 - H ^ 2) * D := by
        simp only [pb1, pb2, dot, Prod.fst_sub, Prod.snd_sub, hDd]; ring
      rw [e1, e2]
      have : 2 * H / (1 - H ^ 2) * ((1 - H ^ 2) * D) = 2 * H * D := by field_simp
      rw [this]
  obtain ⟨θa, hθa⟩ := hla
  obtain ⟨θb, hθb⟩ := hlb
  refine ⟨fun i => if i = a then θa else θb, fun x hx => ?_⟩
  -- the two bounds |cross d (x - V a)| ≤ H/2 * D on the hull
  have hup : 0 ≤ H / 2 * D - cross d (x - V a) := by
    have := hull_affine_nonneg (V := V) (al := d.2) (be := -d.1)
      (ga := H / 2 * D - d.2 * (V a).1 + d.1 * (V a).2) (fun k => by
        have hk := (abs_le.mp (hall k)).2
        simp only [cross, Prod.fst_sub, Prod.snd_sub] at hk
        nlinarith) hx
    simp only [cross, Prod.fst_sub, Prod.snd_sub]
    nlinarith
  have hlo : 0 ≤ H / 2 * D + cross d (x - V a) := by
    have := hull_affine_nonneg (V := V) (al := -d.2) (be := d.1)
      (ga := H / 2 * D + d.2 * (V a).1 - d.1 * (V a).2) (fun k => by
        have hk := (abs_le.mp (hall k)).1
        simp only [cross, Prod.fst_sub, Prod.snd_sub] at hk
        nlinarith) hx
    simp only [cross, Prod.fst_sub, Prod.snd_sub]
    nlinarith
  simp only [cross, Prod.fst_sub, Prod.snd_sub] at hup hlo
  have hba : V b = (( V a).1 + d.1, (V a).2 + d.2) := by
    ext <;> simp [hd]
  by_cases hside : D / 2 ≤ dot d (x - V a)
  · refine mem_iUnion.mpr ⟨a, ?_⟩
    simp only [ite_true]
    apply hθa
    simp only [dot, Prod.fst_sub, Prod.snd_sub] at hside
    constructor
    · simp only [pa1, cross, Prod.fst_sub, Prod.snd_sub]
      nlinarith [mul_le_mul_of_nonneg_left hside hH0.le]
    · simp only [pa2, cross, Prod.fst_sub, Prod.snd_sub]
      nlinarith [mul_le_mul_of_nonneg_left hside hH0.le]
  · have hside' : dot d (x - V a) < D / 2 := not_le.mp hside
    refine mem_iUnion.mpr ⟨b, ?_⟩
    have hne : ¬ b = a := fun h => hab h.symm
    simp only [hne, ite_false]
    apply hθb
    simp only [dot, Prod.fst_sub, Prod.snd_sub] at hside'
    have hb1 : (V b).1 = (V a).1 + d.1 := by simp [hd]
    have hb2 : (V b).2 = (V a).2 + d.2 := by simp [hd]
    constructor
    · simp only [pb1, cross, Prod.fst_sub, Prod.snd_sub, hb1, hb2]
      nlinarith [mul_le_mul_of_nonneg_left hside'.le hH0.le]
    · simp only [pb2, cross, Prod.fst_sub, Prod.snd_sub, hb1, hb2]
      nlinarith [mul_le_mul_of_nonneg_left hside'.le hH0.le]

/-! ### The two constants -/

theorem sqrt_five_lt : √5 < 2.2361 := by
  rw [sqrt_lt' (by norm_num)]; norm_num

/-- `7265/10000 < tan (π/5)`. -/
theorem tan_pi_div_five_gt : (7265 : ℝ) / 10000 < tan (π / 5) := by
  have hc : cos (π / 5) = (1 + √5) / 4 := cos_pi_div_five
  have hs0 : 0 < sin (π / 5) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hc0 : 0 < cos (π / 5) := by rw [hc]; positivity
  have hsq : sin (π / 5) ^ 2 = 1 - cos (π / 5) ^ 2 := by
    have := sin_sq_add_cos_sq (π / 5); linarith
  have h5a : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h5b := sqrt_five_lt
  have h5c : 0 ≤ √5 := sqrt_nonneg 5
  rw [tan_eq_sin_div_cos, lt_div_iff₀ hc0]
  have key : (7265 / 10000 * cos (π / 5)) ^ 2 < sin (π / 5) ^ 2 := by
    rw [hsq, hc]; nlinarith
  by_contra hneg
  have hle : sin (π / 5) ≤ 7265 / 10000 * cos (π / 5) := not_lt.mp hneg
  nlinarith [mul_self_le_mul_self hs0.le hle]

theorem pi_div_five_lt : π / 5 < π / 2 := by linarith [pi_pos]

/-- `2H / (1 - H²) ≤ tan (π/5)` for `H = 3249/10000` (so `2 arctan H ≤ π/5`). -/
theorem thin_constant : 2 * ((3249 : ℝ) / 10000) / (1 - (3249 / 10000) ^ 2) ≤ tan (π / 5) := by
  have h := tan_pi_div_five_gt
  have : 2 * ((3249 : ℝ) / 10000) / (1 - (3249 / 10000) ^ 2) ≤ 7265 / 10000 := by norm_num
  linarith

end XrayMath.Floodlights
