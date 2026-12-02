import Mathlib

/-!
# Phantom grains from twin variants: exact statements (standalone check)

Results folder `results/laue-phantom-grains` (claude-opus-5-5, 2026-11-29).

Vocabulary (plain mathlib, integers only):
* an integer vector is `Fin 3 → ℤ`; `dotZ` is the dot product and `nrm v = v ⬝ v`;
* `Primitive v` means the entries of `v` have gcd one, in Bézout form `∃ u, u ⬝ v = 1`;
* the reflection conditions: `Allowed P z` always, `Allowed I z` iff `z₀+z₁+z₂` is even,
  `Allowed F z` iff all entries have the same parity;
* `ShortBy k M lam x`: the line `ℚx` carries a nonzero allowed integer vector `z` with
  `lam * |z|² ≤ M`. A line is on the cutoff-`M` list exactly when `ShortBy k M 1` holds
  (the first allowed harmonic has squared length at most `M`);
* `twinB a v = 2 a (a ⬝ v) - 3 v` is three times the half turn about the body diagonal `a`
  (entries `±1`); the half turn represents the Σ3 twin class of that diagonal. A grain in that
  twin orientation relative to the phantom explains the phantom's line `v` exactly when the
  line through `twinB a v` is on the grain's own list.

Contents:
1. `twinB_twinB`, `nrm_twinB`: the half turn is an involutive isometry (scaled by 3).
2. `twin_explained`: for a primitive phantom line `v` on the list, the twin of diagonal `a`
   explains it iff `3 ∣ a ⬝ v` or the line also carries an allowed vector `z` with `9|z|² ≤ M`.
   (Lines of the coincidence sublattice always match; the others only at a nine times larger
   cutoff.)
3. `union_explained`: the same for any set of twin variants.
4. `planes_card`: in `(ZMod 3)³` the union of the planes `a^⊥` over the first `j` diagonals has
   9, 15, 19, 21 elements (`j = 1..4`); these are the numerators of the limiting fractions
   9/27, 15/27, 19/27, 21/27.
5. `counts_P20` ... `counts_F100`: exact numbers of phantom lines explained by `j = 1..4` twin
   variants at cutoffs 20, 50 and 100 for the P, I and F lists, by kernel evaluation
   (`decide +kernel`), together with `lines_spec`, `lines_complete` and `test_iff`, which connect
   the computed lists to the definitions.
7. (T2, namespace `LaueCert`) `cell_bound`, `certificate_sound`, `outside_of_score`: soundness of a
   per-pattern covering certificate for the spot score; `disp_sq`, `cell_of_trace`: the cell radius
   from the rotation angle in trace form.

8. (namespace `LaueBox`) `rot_disp`, `unit_proj_lip`, `box_disp`, `rodrigues_box`: the Rodrigues box
   lemma (cell radius `2√3 h` for a cube of half-width `h`) in quaternion form.

Limits as `M → ∞` and the extremal search are not in this file (see PROOF.md).
-/

namespace LauePhantom

abbrev ZV := Fin 3 → ℤ

def dotZ (a v : ZV) : ℤ := a 0 * v 0 + a 1 * v 1 + a 2 * v 2

def nrm (v : ZV) : ℤ := dotZ v v

/-- Three times the half turn about the body diagonal `a`. -/
def twinB (a v : ZV) : ZV := fun i => 2 * a i * dotZ a v - 3 * v i

def Diag (a : ZV) : Prop := ∀ i, a i = 1 ∨ a i = -1

def Primitive (v : ZV) : Prop := ∃ u : ZV, dotZ u v = 1

inductive Kind
  | P
  | I
  | F
  deriving DecidableEq

def Allowed : Kind → ZV → Prop
  | .P, _ => True
  | .I, z => 2 ∣ z 0 + z 1 + z 2
  | .F, z => 2 ∣ z 0 - z 1 ∧ 2 ∣ z 1 - z 2

instance (k : Kind) (z : ZV) : Decidable (Allowed k z) := by
  cases k <;> simp only [Allowed] <;> infer_instance

/-- Two integer vectors span the same line. -/
def Par (x y : ZV) : Prop := ∃ c d : ℤ, c ≠ 0 ∧ d ≠ 0 ∧ c • x = d • y

/-- The line through `x` carries a nonzero allowed vector `z` with `lam * |z|² ≤ M`. -/
def ShortBy (k : Kind) (M lam : ℤ) (x : ZV) : Prop :=
  ∃ z : ZV, z ≠ 0 ∧ Allowed k z ∧ lam * nrm z ≤ M ∧ Par z x

/-! ## 1. Algebra of the twin half turn -/

theorem diag_sq {a : ZV} (ha : Diag a) (i : Fin 3) : a i * a i = 1 := by
  rcases ha i with h | h <;> rw [h] <;> norm_num

theorem diag_dot {a : ZV} (ha : Diag a) : dotZ a a = 3 := by
  unfold dotZ; rw [diag_sq ha 0, diag_sq ha 1, diag_sq ha 2]; norm_num

theorem dot_twinB {a : ZV} (ha : Diag a) (v : ZV) : dotZ a (twinB a v) = 3 * dotZ a v := by
  have h := diag_dot ha
  simp only [dotZ, twinB] at h ⊢
  linear_combination (2 * (a 0 * v 0 + a 1 * v 1 + a 2 * v 2)) * h

theorem twinB_twinB {a : ZV} (ha : Diag a) (v : ZV) : twinB a (twinB a v) = 9 • v := by
  funext i
  have h := dot_twinB ha v
  simp only [twinB, Pi.smul_apply, smul_eq_mul] at h ⊢
  rw [h]; ring

theorem nrm_twinB {a : ZV} (ha : Diag a) (v : ZV) : nrm (twinB a v) = 9 * nrm v := by
  have h := diag_dot ha
  simp only [nrm, dotZ, twinB] at h ⊢
  linear_combination (4 * (a 0 * v 0 + a 1 * v 1 + a 2 * v 2) ^ 2) * h

/-- The scaled half turn is symmetric. -/
theorem dot_twinB_comm (a y x : ZV) : dotZ y (twinB a x) = dotZ (twinB a y) x := by
  simp only [dotZ, twinB]; ring

theorem twinB_smul (a v : ZV) (m : ℤ) : twinB a (m • v) = m • twinB a v := by
  funext i; simp only [twinB, dotZ, Pi.smul_apply, smul_eq_mul]; ring

theorem nrm_smul (v : ZV) (m : ℤ) : nrm (m • v) = m ^ 2 * nrm v := by
  simp only [nrm, dotZ, Pi.smul_apply, smul_eq_mul]; ring

theorem nrm_nonneg (v : ZV) : 0 ≤ nrm v := by
  unfold nrm dotZ; nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]

theorem eq_zero_of_nrm {v : ZV} (h : nrm v = 0) : v = 0 := by
  unfold nrm dotZ at h
  have h0 : v 0 = 0 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  have h1 : v 1 = 0 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  funext i; fin_cases i <;> simp [h0, h1, h2]

/-! ## 2. Parity: reflection conditions are invariant under even changes -/

theorem allowed_of_even_diff (k : Kind) {x y : ZV} (h : ∀ i, 2 ∣ x i - y i) :
    Allowed k x ↔ Allowed k y := by
  cases k
  · simp [Allowed]
  · simp only [Allowed]
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    constructor <;> intro hh <;> omega
  · simp only [Allowed]
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    constructor <;> rintro ⟨hh1, hh2⟩ <;> constructor <;> omega

theorem allowed_twinB (k : Kind) (a v : ZV) : Allowed k (twinB a v) ↔ Allowed k v := by
  apply allowed_of_even_diff
  intro i; simp only [twinB]
  exact ⟨a i * dotZ a v - 2 * v i, by ring⟩

/-! ## 3. Lines through a primitive vector -/

theorem eq_smul_of_par {z v : ZV} (hv : Primitive v) (h : Par z v) : z = dotZ (Classical.choose hv) z • v := by
  obtain ⟨c, d, hc, hd, hcd⟩ := h
  set u := Classical.choose hv with hu
  have hu1 : dotZ u v = 1 := Classical.choose_spec hv
  have key : c * dotZ u z = d := by
    have := congrArg (dotZ u) hcd
    simp only [dotZ, Pi.smul_apply, smul_eq_mul] at this hu1 ⊢
    linear_combination this + d * hu1
  funext i
  have hi := congrFun hcd i
  simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
  apply mul_left_cancel₀ hc
  rw [hi, ← key]; ring

theorem primitive_ne_zero {v : ZV} (hv : Primitive v) : v ≠ 0 := by
  rintro rfl
  obtain ⟨u, hu⟩ := hv
  simp [dotZ] at hu

/-- If `3 ∤ a ⬝ v` and `v` is primitive, then so is `twinB a v`. -/
theorem primitive_twinB {a v : ZV} (ha : Diag a) (hv : Primitive v) (h3 : ¬ (3 : ℤ) ∣ dotZ a v) :
    Primitive (twinB a v) := by
  obtain ⟨u, hu⟩ := hv
  -- the first entry of twinB a v is prime to 3
  have he : ¬ (3 : ℤ) ∣ twinB a v 0 := by
    intro h
    apply h3
    have h' : (3 : ℤ) ∣ 2 * a 0 * dotZ a v := by
      have : 2 * a 0 * dotZ a v = twinB a v 0 + 3 * v 0 := by simp only [twinB]; ring
      rw [this]; exact dvd_add h (dvd_mul_right 3 _)
    have h'' : (3 : ℤ) ∣ 2 * a 0 * (2 * a 0 * dotZ a v) := dvd_mul_of_dvd_right h' _
    have e : 2 * a 0 * (2 * a 0 * dotZ a v) = 4 * dotZ a v := by
      have := diag_sq ha 0
      linear_combination (4 * dotZ a v) * this
    rw [e] at h''
    omega
  have hcop : IsCoprime (9 : ℤ) (twinB a v 0) := by
    have h3c : IsCoprime (3 : ℤ) (twinB a v 0) :=
      (Irreducible.coprime_iff_not_dvd Int.prime_three.irreducible).mpr he
    have := h3c.pow_left (m := 2)
    norm_num at this
    exact this
  obtain ⟨α, β, hab⟩ := hcop
  refine ⟨α • twinB a u + β • (fun i => if i = 0 then 1 else 0), ?_⟩
  have h9 : dotZ (twinB a u) (twinB a v) = 9 := by
    rw [← dot_twinB_comm, twinB_twinB ha]
    simp only [dotZ, Pi.smul_apply, smul_eq_mul] at hu ⊢
    linear_combination 9 * hu
  have : dotZ (α • twinB a u + β • (fun i => if i = 0 then (1 : ℤ) else 0)) (twinB a v)
      = α * dotZ (twinB a u) (twinB a v) + β * twinB a v 0 := by
    simp only [dotZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp
    ring
  rw [this, h9]; linear_combination hab

/-! ## 4. The main lemma -/

/-- **Twin explanation.** Let `v` be a primitive phantom line on the cutoff-`M` list. The twin
variant of diagonal `a` explains `v` (the same laboratory line is on the twin's list) iff
`3 ∣ a ⬝ v` (coincidence sublattice) or the line carries an allowed vector `z` with `9|z|² ≤ M`. -/
theorem twin_explained (k : Kind) (M : ℤ) {a v : ZV} (ha : Diag a) (hv : Primitive v)
    (hin : ShortBy k M 1 v) :
    ShortBy k M 1 (twinB a v) ↔ (3 ∣ dotZ a v ∨ ShortBy k M 9 v) := by
  constructor
  · intro ⟨z', hz'0, hz'a, hz'M, hz'p⟩
    by_cases h3 : (3 : ℤ) ∣ dotZ a v
    · exact Or.inl h3
    right
    have hp := primitive_twinB ha hv h3
    set m := dotZ (Classical.choose hp) z'
    have hz' : z' = m • twinB a v := eq_smul_of_par hp hz'p
    have hm : m ≠ 0 := by
      intro h0; apply hz'0; rw [hz', h0, zero_smul]
    refine ⟨m • v, ?_, ?_, ?_, ⟨1, m, one_ne_zero, hm, by rw [one_smul]⟩⟩
    · intro h0; apply hz'0; rw [hz', ← twinB_smul, h0]; funext i; simp [twinB, dotZ]
    · rw [← allowed_twinB, twinB_smul, ← hz']; exact hz'a
    · have : nrm z' = 9 * nrm (m • v) := by rw [hz', ← twinB_smul, nrm_twinB ha]
      linarith
  · rintro (h3 | ⟨z, hz0, hza, hzM, hzp⟩)
    · obtain ⟨z, hz0, hza, hzM, hzp⟩ := hin
      have hz : z = dotZ (Classical.choose hv) z • v := eq_smul_of_par hv hzp
      set m := dotZ (Classical.choose hv) z
      obtain ⟨t, ht⟩ := h3
      have hm : m ≠ 0 := by intro h0; apply hz0; rw [hz, h0, zero_smul]
      let w : ZV := fun i => 2 * a i * (m * t) - z i
      have h3w : (3 : ℤ) • w = m • twinB a v := by
        funext i
        have hzi := congrFun hz i
        simp only [Pi.smul_apply, smul_eq_mul] at hzi ⊢
        simp only [w, twinB, ht, hzi]; ring
      have hwn : nrm w = nrm z := by
        have e1 : nrm ((3 : ℤ) • w) = 9 * nrm w := by rw [nrm_smul]; ring
        have e2 : nrm (m • twinB a v) = 9 * nrm z := by
          rw [nrm_smul, nrm_twinB ha, hz, nrm_smul]; ring
        rw [h3w] at e1; linarith
      refine ⟨w, ?_, ?_, ?_, ⟨3, m, by norm_num, hm, h3w⟩⟩
      · intro h0
        apply hz0
        apply eq_zero_of_nrm
        rw [← hwn, h0]; simp [nrm, dotZ]
      · rw [allowed_of_even_diff k (y := z) (fun i => ⟨a i * (m * t) - z i, by simp only [w]; ring⟩)]
        exact hza
      · linarith
    · obtain ⟨c, d, hc, hd, hcd⟩ := hzp
      refine ⟨twinB a z, ?_, (allowed_twinB k a z).mpr hza, ?_, ⟨c, d, hc, hd, ?_⟩⟩
      · intro h0; apply hz0; apply eq_zero_of_nrm
        have h1 := nrm_twinB ha z
        have h00 : nrm (0 : ZV) = 0 := by simp [nrm, dotZ]
        rw [h0, h00] at h1; linarith
      · rw [nrm_twinB ha]; linarith
      · rw [← twinB_smul, ← twinB_smul, hcd]

/-- Several twin variants: `v` is explained by one of the diagonals in `D` iff `3 ∣ a ⬝ v` for
some `a ∈ D`, or the line carries an allowed vector `z` with `9|z|² ≤ M` (and `D` is nonempty). -/
theorem union_explained (k : Kind) (M : ℤ) (D : List ZV) (hD : ∀ a ∈ D, Diag a) (hne : D ≠ [])
    {v : ZV} (hv : Primitive v) (hin : ShortBy k M 1 v) :
    (∃ a ∈ D, ShortBy k M 1 (twinB a v)) ↔ ((∃ a ∈ D, 3 ∣ dotZ a v) ∨ ShortBy k M 9 v) := by
  constructor
  · rintro ⟨a, haD, h⟩
    rcases (twin_explained k M (hD a haD) hv hin).mp h with h3 | h9
    · exact Or.inl ⟨a, haD, h3⟩
    · exact Or.inr h9
  · rintro (⟨a, haD, h3⟩ | h9)
    · exact ⟨a, haD, (twin_explained k M (hD a haD) hv hin).mpr (Or.inl h3)⟩
    · obtain ⟨a, haD⟩ := List.exists_mem_of_ne_nil D hne
      exact ⟨a, haD, (twin_explained k M (hD a haD) hv hin).mpr (Or.inr h9)⟩

/-! ## 5. The planes modulo 3 -/

def diags : List ZV := [![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![-1, 1, 1]]

theorem diags_diag : ∀ a ∈ diags, Diag a := by
  intro a ha
  simp only [diags, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> intro i <;> fin_cases i <;> simp

def diags3 : List (Fin 3 → ZMod 3) := [![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![-1, 1, 1]]

/-- Union of the planes `a^⊥` in `(ZMod 3)³` for the first `j` body diagonals. -/
def planes (j : ℕ) : Finset (Fin 3 → ZMod 3) :=
  Finset.univ.filter (fun x => ∃ a ∈ diags3.take j, a 0 * x 0 + a 1 * x 1 + a 2 * x 2 = 0)

theorem planes_card :
    (planes 1).card = 9 ∧ (planes 2).card = 15 ∧ (planes 3).card = 19 ∧ (planes 4).card = 21 := by
  decide +kernel

/-- The six nonzero residues off all four planes are the coordinate classes `±eᵢ`. -/
theorem off_planes : (Finset.univ.filter (fun x : Fin 3 → ZMod 3 => x ∉ planes 4)) =
    {![1, 0, 0], ![2, 0, 0], ![0, 1, 0], ![0, 2, 0], ![0, 0, 1], ![0, 0, 2]} := by
  decide +kernel

/-! ## 6. Exact counts at cutoff 20, by kernel evaluation -/

def weightZ (k : Kind) (v : ZV) : ℤ := if Allowed k v then 1 else 4

/-- Squared length of the first allowed harmonic. -/
def heightZ (k : Kind) (v : ZV) : ℤ := weightZ k v * nrm v

def canonical (v : ZV) : Bool :=
  decide (0 < v 0 ∨ (v 0 = 0 ∧ 0 < v 1) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ 0 < v 2))

def gcd3 (v : ZV) : ℕ := Int.gcd (v 0) (Int.gcd (v 1) (v 2))

def box (r : ℕ) : List ZV :=
  let R : List ℤ := (List.range (2 * r + 1)).map (fun n : ℕ => (n : ℤ) - r)
  R.flatMap (fun x => R.flatMap (fun y => R.map (fun z => ![x, y, z])))

/-- The cutoff-`M` line list: canonical primitive representatives with height at most `M`. -/
def lines (k : Kind) (M : ℤ) (r : ℕ) : List ZV :=
  (box r).filter (fun v => canonical v && gcd3 v == 1 && decide (heightZ k v ≤ M))

/-- Decidable form of "explained by the first `j` twin variants". -/
def twinTest (k : Kind) (M : ℤ) (j : ℕ) (v : ZV) : Bool :=
  decide ((∃ a ∈ diags.take j, (3 : ℤ) ∣ dotZ a v) ∨ 9 * heightZ k v ≤ M)

def countRow (k : Kind) (M : ℤ) (r : ℕ) : List ℕ :=
  (lines k M r).length :: [1, 2, 3, 4].map (fun j => ((lines k M r).filter (twinTest k M j)).length)

theorem counts_P20 : countRow .P 20 4 = [157, 55, 89, 111, 121] := by decide +kernel
theorem counts_I20 : countRow .I 20 4 = [85, 31, 50, 63, 70] := by decide +kernel
theorem counts_F20 : countRow .F 20 4 = [49, 16, 27, 33, 34] := by decide +kernel
theorem counts_P50 : countRow .P 50 7 = [625, 205, 339, 427, 469] := by decide +kernel
theorem counts_I50 : countRow .I 50 7 = [325, 109, 183, 231, 253] := by decide +kernel
theorem counts_F50 : countRow .F 50 7 = [133, 43, 70, 88, 97] := by decide +kernel
theorem counts_P100 : countRow .P 100 10 = [1729, 577, 955, 1207, 1333] := by decide +kernel
theorem counts_I100 : countRow .I 100 10 = [889, 295, 491, 621, 685] := by decide +kernel
theorem counts_F100 : countRow .F 100 10 = [433, 139, 227, 289, 325] := by decide +kernel

/-! ### Connecting the computed lists with the definitions -/

theorem primitive_of_gcd {v : ZV} (h : gcd3 v = 1) : Primitive v := by
  unfold gcd3 at h
  set g : ℤ := ((Int.gcd (v 1) (v 2) : ℕ) : ℤ) with hg
  have e1 := Int.gcd_eq_gcd_ab (v 0) g
  have e2 := Int.gcd_eq_gcd_ab (v 1) (v 2)
  rw [h, Nat.cast_one] at e1
  rw [← hg] at e2
  refine ⟨![Int.gcdA (v 0) g, Int.gcdB (v 0) g * Int.gcdA (v 1) (v 2),
            Int.gcdB (v 0) g * Int.gcdB (v 1) (v 2)], ?_⟩
  simp only [dotZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination (-1 : ℤ) * e1 + (-(Int.gcdB (v 0) g)) * e2

/-- Doubling makes every vector allowed. -/
theorem allowed_two (k : Kind) (v : ZV) : Allowed k ((2 : ℤ) • v) := by
  cases k
  · simp only [Allowed]
  · simp only [Allowed, Pi.smul_apply, smul_eq_mul]
    exact ⟨v 0 + v 1 + v 2, by ring⟩
  · simp only [Allowed, Pi.smul_apply, smul_eq_mul]
    exact ⟨⟨v 0 - v 1, by ring⟩, ⟨v 1 - v 2, by ring⟩⟩

/-- An allowed multiple of a non-allowed vector is an even multiple. -/
theorem even_of_allowed_smul (k : Kind) {v : ZV} {m : ℤ} (hv : ¬ Allowed k v)
    (hm : Allowed k (m • v)) : 2 ∣ m := by
  by_contra hodd
  apply hv
  rw [allowed_of_even_diff k (y := m • v)]
  · exact hm
  · intro i
    simp only [Pi.smul_apply, smul_eq_mul]
    obtain ⟨q, hq⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
    exact ⟨-(q * v i), by rw [hq]; ring⟩

/-- For a primitive line, `ShortBy k M lam` is the condition `lam * height ≤ M`. -/
theorem shortBy_iff (k : Kind) (M lam : ℤ) (hlam : 0 ≤ lam) {v : ZV} (hv : Primitive v) :
    ShortBy k M lam v ↔ lam * heightZ k v ≤ M := by
  constructor
  · rintro ⟨z, hz0, hza, hzM, hzp⟩
    have hz := eq_smul_of_par hv hzp
    set m := dotZ (Classical.choose hv) z
    have hm : m ≠ 0 := by intro h0; apply hz0; rw [hz, h0, zero_smul]
    have hn : nrm z = m ^ 2 * nrm v := by rw [hz, nrm_smul]
    have hnv := nrm_nonneg v
    unfold heightZ weightZ
    split_ifs with ha
    · have h1 : 1 ≤ m ^ 2 := by
        rcases lt_trichotomy m 0 with h | h | h
        · nlinarith
        · exact absurd h hm
        · nlinarith
      have h2 : nrm v ≤ nrm z := by rw [hn]; nlinarith
      have := mul_le_mul_of_nonneg_left h2 hlam
      linarith
    · have h2 : 2 ∣ m := even_of_allowed_smul k ha (hz ▸ hza)
      have h4 : 4 ≤ m ^ 2 := by
        obtain ⟨q, hq⟩ := h2
        have hq0 : q ≠ 0 := by rintro rfl; apply hm; rw [hq]; ring
        have h1 : 1 ≤ q ^ 2 := by
          rcases lt_trichotomy q 0 with h | h | h
          · nlinarith
          · exact absurd h hq0
          · nlinarith
        rw [hq]; nlinarith
      have h5 : 4 * nrm v ≤ nrm z := by rw [hn]; nlinarith
      have := mul_le_mul_of_nonneg_left h5 hlam
      linarith
  · intro h
    have hv0 := primitive_ne_zero hv
    unfold heightZ weightZ at h
    split_ifs at h with ha
    · exact ⟨v, hv0, ha, by linarith, ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩⟩
    · refine ⟨(2 : ℤ) • v, ?_, allowed_two k v, ?_, ⟨1, 2, one_ne_zero, two_ne_zero, by rw [one_smul]⟩⟩
      · intro h0; apply hv0; funext i; have := congrFun h0 i; simp at this; exact this
      · rw [nrm_smul]; linarith

theorem lines_spec {k : Kind} {M : ℤ} {r : ℕ} {v : ZV} (h : v ∈ lines k M r) :
    Primitive v ∧ ShortBy k M 1 v := by
  simp only [lines, List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hp := primitive_of_gcd h.2.1.2
  exact ⟨hp, (shortBy_iff k M 1 zero_le_one hp).mpr (by linarith [h.2.2])⟩

/-- On the computed list, `twinTest` is exactly "explained by one of the first `j` twin variants". -/
theorem test_iff {k : Kind} {M : ℤ} {r j : ℕ} (hj : 1 ≤ j) {v : ZV} (h : v ∈ lines k M r) :
    twinTest k M j v = true ↔ ∃ a ∈ diags.take j, ShortBy k M 1 (twinB a v) := by
  obtain ⟨hp, hin⟩ := lines_spec h
  have hD : ∀ a ∈ diags.take j, Diag a := fun a ha => diags_diag a (List.mem_of_mem_take ha)
  have hne : diags.take j ≠ [] := by
    cases j with
    | zero => omega
    | succ n => simp [diags]
  rw [union_explained k M _ hD hne hp hin, shortBy_iff k M 9 (by norm_num) hp]
  simp [twinTest]

theorem mem_R {r : ℕ} {x : ℤ} (h1 : -(r : ℤ) ≤ x) (h2 : x ≤ r) :
    x ∈ (List.range (2 * r + 1)).map (fun n : ℕ => (n : ℤ) - r) := by
  rw [List.mem_map]
  exact ⟨(x + r).toNat, by rw [List.mem_range]; omega, by omega⟩

theorem mem_box {r : ℕ} {v : ZV} (h : ∀ i, -(r : ℤ) ≤ v i ∧ v i ≤ r) : v ∈ box r := by
  simp only [box, List.mem_flatMap]
  refine ⟨v 0, mem_R (h 0).1 (h 0).2, v 1, mem_R (h 1).1 (h 1).2, ?_⟩
  rw [List.mem_map]
  exact ⟨v 2, mem_R (h 2).1 (h 2).2, by funext i; fin_cases i <;> rfl⟩

/-- Completeness: every canonical primitive line with height at most `M` is on the list
`lines k M r` as soon as `M ≤ r²`. (Each line has exactly one canonical primitive
representative, so `countRow` counts lines.) -/
theorem lines_complete {k : Kind} {M : ℤ} {r : ℕ} (hr : M ≤ (r : ℤ) * r) {v : ZV}
    (hc : canonical v = true) (hg : gcd3 v = 1) (hh : heightZ k v ≤ M) : v ∈ lines k M r := by
  have hn : nrm v ≤ M := by
    have := nrm_nonneg v
    unfold heightZ weightZ at hh; split_ifs at hh <;> linarith
  have hb : ∀ i, -(r : ℤ) ≤ v i ∧ v i ≤ r := by
    intro i
    have hsq : v i * v i ≤ (r : ℤ) * r := by
      have : v i * v i ≤ nrm v := by
        unfold nrm dotZ
        fin_cases i <;> simp <;> nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
      linarith
    have hr0 : (0 : ℤ) ≤ r := by positivity
    constructor <;> nlinarith
  simp only [lines, List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨mem_box hb, ⟨hc, hg⟩, hh⟩

end LauePhantom

/-!
## 7. Per-pattern certificate (T2): soundness of the cell bound and of the covering check

Real vectors `Fin 3 → ℝ`, matrices `Matrix (Fin 3) (Fin 3) ℝ`. Observed spots are a finite set `Y`
of unit vectors (one representative per unsigned line), predicted reciprocal directions a finite set
`H`. The spot score of an orientation `R` at chord tolerance `c` counts observed spots `y` within
chord `c` of `± R h` for some `h ∈ H`. A cell is a centre `R₀` with a radius `d` such that every
predicted vector moves by at most `d` between `R₀` and any rotation of the cell; the trace-form lemma
`disp_two` supplies `d` from the rotation angle. The checker verifies a finite list of cells: each
centre's score at tolerance `d + c` is at most `s₂`. Soundness: every orientation in the covered set
scores at most `s₂`, so any orientation scoring more lies outside it.
-/

namespace LaueCert
open Matrix

abbrev V := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def sq (x : V) : ℝ := x ⬝ᵥ x

def close (c : ℝ) (u v : V) : Prop := sq (u - v) ≤ c ^ 2

def lineClose (c : ℝ) (u v : V) : Prop := close c u v ∨ close c u (-v)

theorem sq_nonneg' (x : V) : 0 ≤ sq x := by
  unfold sq dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem cauchy (a b : V) : (a ⬝ᵥ b) ^ 2 ≤ sq a * sq b := by
  simp only [sq, dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
    sq_nonneg (a 1 * b 2 - a 2 * b 1)]

theorem close_trans {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) {u v w : V}
    (h1 : close c u v) (h2 : close d v w) : close (c + d) u w := by
  unfold close at *
  have e : u - w = (u - v) + (v - w) := by abel
  rw [e]
  have hab : (u - v) ⬝ᵥ (v - w) ≤ c * d := by
    have : ((u - v) ⬝ᵥ (v - w)) ^ 2 ≤ (c * d) ^ 2 := by
      calc _ ≤ sq (u - v) * sq (v - w) := cauchy _ _
        _ ≤ c ^ 2 * d ^ 2 := mul_le_mul h1 h2 (sq_nonneg' _) (sq_nonneg _)
        _ = (c * d) ^ 2 := by ring
    nlinarith [mul_nonneg hc hd]
  have : sq ((u - v) + (v - w)) = sq (u - v) + 2 * ((u - v) ⬝ᵥ (v - w)) + sq (v - w) := by
    simp only [sq, add_dotProduct, dotProduct_add, dotProduct_comm (v - w) (u - v)]; ring
  rw [this]; nlinarith

open Classical in
/-- Number of observed spots explained by some predicted direction at chord tolerance `c`. -/
noncomputable def spotScore (R : Mat) (c : ℝ) (H Y : Finset V) : ℕ :=
  (Y.filter (fun y => ∃ h ∈ H, lineClose c (R *ᵥ h) y)).card

/-- Cell lemma: moving every predicted image by at most `d` costs at most `d` of tolerance. -/
theorem cell_bound {R R₀ : Mat} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (H Y : Finset V)
    (hmove : ∀ h ∈ H, close d (R₀ *ᵥ h) (R *ᵥ h)) :
    spotScore R c H Y ≤ spotScore R₀ (d + c) H Y := by
  classical
  unfold spotScore
  apply Finset.card_le_card
  intro y hy
  simp only [Finset.mem_filter] at hy ⊢
  obtain ⟨hyY, h, hH, hcl⟩ := hy
  refine ⟨hyY, h, hH, ?_⟩
  rcases hcl with hcl | hcl
  · exact Or.inl (close_trans hd hc (hmove h hH) hcl)
  · exact Or.inr (close_trans hd hc (hmove h hH) hcl)

/-- **Certificate soundness.** If finitely many cells cover a set `X` of orientations and every
cell passes the inflated check, every orientation of `X` explains at most `s₂` spots. -/
theorem certificate_sound {ι : Type*} (H Y : Finset V) (cells : Finset ι) (center : ι → Mat)
    (rad : ι → ℝ) (X : Set Mat) {c : ℝ} (s₂ : ℕ) (hc : 0 ≤ c) (hrad : ∀ j ∈ cells, 0 ≤ rad j)
    (cover : ∀ R ∈ X, ∃ j ∈ cells, ∀ h ∈ H, close (rad j) (center j *ᵥ h) (R *ᵥ h))
    (check : ∀ j ∈ cells, spotScore (center j) (rad j + c) H Y ≤ s₂) :
    ∀ R ∈ X, spotScore R c H Y ≤ s₂ := by
  intro R hR
  obtain ⟨j, hj, hmove⟩ := cover R hR
  exact (cell_bound hc (hrad j hj) H Y hmove).trans (check j hj)

/-- Consequence used in practice: an orientation that explains more than `s₂` spots (for
example the true grain, when more than `s₂` of its spots were detected within tolerance) lies
outside the covered set `X`, i.e. inside one of the listed solution regions. -/
theorem outside_of_score {ι : Type*} (H Y : Finset V) (cells : Finset ι) (center : ι → Mat)
    (rad : ι → ℝ) (X : Set Mat) {c : ℝ} (s₂ : ℕ) (hc : 0 ≤ c) (hrad : ∀ j ∈ cells, 0 ≤ rad j)
    (cover : ∀ R ∈ X, ∃ j ∈ cells, ∀ h ∈ H, close (rad j) (center j *ᵥ h) (R *ᵥ h))
    (check : ∀ j ∈ cells, spotScore (center j) (rad j + c) H Y ≤ s₂)
    {R : Mat} (hs : s₂ < spotScore R c H Y) : R ∉ X := fun hR =>
  absurd (certificate_sound H Y cells center rad X s₂ hc hrad cover check R hR) (not_le.mpr hs)

/-! ### The cell radius from the rotation angle (trace form) -/

structure Proper (R : Mat) : Prop where
  orth : Rᵀ * R = 1
  det : R.det = 1

theorem preserves_dot {R : Mat} (r : Proper R) (x y : V) : (R *ᵥ x) ⬝ᵥ (R *ᵥ y) = x ⬝ᵥ y := by
  rw [← dotProduct_transpose_mulVec, mulVec_mulVec, r.orth, one_mulVec]
  exact dotProduct_comm _ _

theorem Proper.mul {R S : Mat} (r : Proper R) (s : Proper S) : Proper (R * S) := by
  constructor
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, r.orth, Matrix.one_mul, s.orth]
  · rw [det_mul, r.det, s.det, one_mul]

theorem Proper.transpose {R : Mat} (r : Proper R) : Proper Rᵀ := by
  constructor
  · rw [transpose_transpose]; exact mul_eq_one_comm.mp r.orth
  · rw [det_transpose, r.det]

/-- Displacement by a rotation `Q`: `|Qx - x|² = 2|x|² - 2 x⬝Qx ≤ (3 - trace Q)|x|²`. The inequality
`x ⬝ Qx ≥ ((trace Q - 1)/2)|x|²` is the classical fact that the symmetric part of a rotation by
angle `θ` has eigenvalues `1, cos θ, cos θ`; here it is proved from Cayley–Hamilton. -/
theorem disp_sq {Q : Mat} (q : Proper Q) (x : V) : sq (Q *ᵥ x - x) ≤ (3 - trace Q) * sq x := by
  have adjQ : adjugate Q = Qᵀ := by
    have h1 : Q * adjugate Q = 1 := by rw [mul_adjugate, q.det, one_smul]
    calc adjugate Q = (Qᵀ * Q) * adjugate Q := by rw [q.orth, Matrix.one_mul]
      _ = Qᵀ * (Q * adjugate Q) := by rw [Matrix.mul_assoc]
      _ = Qᵀ := by rw [h1, Matrix.mul_one]
  have cayley : Q * Q = trace Q • Q - trace Q • (1 : Mat) + Qᵀ := by
    have h : Q * Q = trace Q • Q - trace (adjugate Q) • (1 : Mat) + adjugate Q := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [adjugate_fin_three, trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    rwa [adjQ, trace_transpose] at h
  have tle : trace Q ≤ 3 := by
    have col : ∀ i, Q 0 i * Q 0 i + Q 1 i * Q 1 i + Q 2 i * Q 2 i = 1 := by
      intro i
      have e := congrFun (congrFun q.orth i) i
      simpa [Matrix.mul_apply, Fin.sum_univ_three] using e
    have h : ∀ i, Q i i ≤ 1 := by
      intro i
      have := col i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk] at this ⊢ <;>
        nlinarith [mul_self_nonneg (Q 0 0 - 1), mul_self_nonneg (Q 1 1 - 1),
          mul_self_nonneg (Q 2 2 - 1), mul_self_nonneg (Q 1 0), mul_self_nonneg (Q 2 0),
          mul_self_nonneg (Q 0 1), mul_self_nonneg (Q 2 1), mul_self_nonneg (Q 0 2),
          mul_self_nonneg (Q 1 2)]
    rw [trace_fin_three]; linarith [h 0, h 1, h 2]
  set t := trace Q
  let K := Q + Qᵀ - (t - 1) • (1 : Mat)
  have hK : K * K = (3 - t) • K := by
    have h2 : Qᵀ * Qᵀ = t • Qᵀ - t • (1 : Mat) + Q := by
      have := congrArg Matrix.transpose cayley
      simpa [transpose_mul, transpose_add, transpose_sub, transpose_smul, transpose_one] using this
    have h3 : Q * Qᵀ = 1 := mul_eq_one_comm.mp q.orth
    have h4 : Qᵀ * Q = 1 := q.orth
    simp only [K, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      Matrix.one_mul, Matrix.mul_one, cayley, h2, h3, h4]
    module
  have hKt : Kᵀ = K := by
    simp only [K, transpose_add, transpose_sub, transpose_smul, transpose_one, transpose_transpose]
    abel
  have hw : x ⬝ᵥ (Qᵀ *ᵥ x) = x ⬝ᵥ (Q *ᵥ x) := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  have hKx : x ⬝ᵥ (K *ᵥ x) = 2 * (x ⬝ᵥ (Q *ᵥ x)) - (t - 1) * (x ⬝ᵥ x) := by
    simp only [K, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hw]
    ring
  have hsq : (K *ᵥ x) ⬝ᵥ (K *ᵥ x) = (3 - t) * (x ⬝ᵥ (K *ᵥ x)) := by
    calc (K *ᵥ x) ⬝ᵥ (K *ᵥ x) = (x ᵥ* K) ⬝ᵥ (K *ᵥ x) := by rw [← mulVec_transpose, hKt]
      _ = x ⬝ᵥ (K *ᵥ (K *ᵥ x)) := (dotProduct_mulVec x K (K *ᵥ x)).symm
      _ = x ⬝ᵥ ((K * K) *ᵥ x) := by rw [mulVec_mulVec]
      _ = (3 - t) * (x ⬝ᵥ (K *ᵥ x)) := by rw [hK, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h3 : 0 ≤ 3 - t := by linarith
  have hnn : 0 ≤ x ⬝ᵥ (K *ᵥ x) := by
    by_contra hneg
    push_neg at hneg
    have hle : (K *ᵥ x) ⬝ᵥ (K *ᵥ x) ≤ 0 := by rw [hsq]; nlinarith
    have h0 : (K *ᵥ x) ⬝ᵥ (K *ᵥ x) = 0 := le_antisymm hle (sq_nonneg' _)
    rw [dotProduct_self_eq_zero] at h0
    rw [h0, dotProduct_zero] at hneg
    exact lt_irrefl _ hneg
  have hn : sq (Q *ᵥ x - x) = 2 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ (Q *ᵥ x)) := by
    have h1 := preserves_dot q x x
    unfold sq
    simp only [sub_dotProduct, dotProduct_sub]
    rw [h1, dotProduct_comm (Q *ᵥ x) x]
    ring
  rw [hn]
  unfold sq
  nlinarith [hKx, hnn]

/-- Trace-form cell radius: if `trace (R₀ᵀ R) ≥ 3 - d²` then every unit vector moves by at most
`d` between `R₀` and `R`. -/
theorem cell_of_trace {R R₀ : Mat} (r : Proper R) (r₀ : Proper R₀) {d : ℝ}
    (htr : 3 - d ^ 2 ≤ trace (R₀ᵀ * R)) (x : V) (hx : sq x = 1) : close d (R₀ *ᵥ x) (R *ᵥ x) := by
  have hQ : Proper (R₀ᵀ * R) := r₀.transpose.mul r
  have h := disp_sq hQ x
  have e : R *ᵥ x - R₀ *ᵥ x = R₀ *ᵥ ((R₀ᵀ * R) *ᵥ x - x) := by
    rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, mul_eq_one_comm.mp r₀.orth, Matrix.one_mul]
  have hn : sq (R₀ *ᵥ ((R₀ᵀ * R) *ᵥ x - x)) = sq ((R₀ᵀ * R) *ᵥ x - x) := preserves_dot r₀ _ _
  unfold close
  have : sq (R₀ *ᵥ x - R *ᵥ x) = sq (R *ᵥ x - R₀ *ᵥ x) := by
    unfold sq; rw [← neg_sub, neg_dotProduct, dotProduct_neg, neg_neg]
  rw [this, e, hn, hx] at *
  rw [hx, mul_one] at h
  linarith

end LaueCert

/-!
## 8. The Rodrigues box lemma (T2 cell radius), in quaternion form

A rotation acts on a pure quaternion `x` by `x ↦ q x q⋆` for a unit quaternion `q`. Rodrigues
coordinates `p` (a pure quaternion) give the unit quaternion `(1 + p)/‖1 + p‖`. `rodrigues_box`: all
rotations whose Rodrigues vectors lie within distance `d` of `p₀` move every `x` by at most `2 d ‖x‖`
from its image under the rotation of `p₀`; for the cube of half-width `h`, `d = √3 h` (AE Lemma 2.3,
here proved).
-/

namespace LaueBox
open Quaternion

/-- Rotating by nearby unit quaternions: `‖q x q⋆ - q' x q'⋆‖ ≤ 2 ‖q - q'‖ ‖x‖`. -/
theorem rot_disp (q q' x : ℍ) (hq : ‖q‖ = 1) (hq' : ‖q'‖ = 1) :
    ‖q * x * star q - q' * x * star q'‖ ≤ 2 * ‖q - q'‖ * ‖x‖ := by
  have e : q * x * star q - q' * x * star q' = (q - q') * x * star q + q' * x * star (q - q') := by
    rw [star_sub]; noncomm_ring
  rw [e]
  calc ‖(q - q') * x * star q + q' * x * star (q - q')‖
      ≤ ‖(q - q') * x * star q‖ + ‖q' * x * star (q - q')‖ := norm_add_le _ _
    _ = ‖q - q'‖ * ‖x‖ * ‖q‖ + ‖q'‖ * ‖x‖ * ‖q - q'‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Quaternion.norm_star, Quaternion.norm_star]
    _ = 2 * ‖q - q'‖ * ‖x‖ := by rw [hq, hq']; ring

/-- Radial projection onto the unit sphere is 1-Lipschitz outside the open unit ball. -/
theorem unit_proj_lip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a b : E}
    (ha : 1 ≤ ‖a‖) (hb : 1 ≤ ‖b‖) : ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ ‖a - b‖ := by
  set r := ‖a‖ with hrdef
  set s := ‖b‖ with hsdef
  have hr : 0 < r := by linarith
  have hs : 0 < s := by linarith
  have hx : ‖r⁻¹ • a‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
  have hy : ‖s⁻¹ • b‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_cancel₀ hs.ne']
  have hc : inner ℝ a b ≤ r * s := real_inner_le_norm a b
  set c := inner ℝ a b with hcdef
  have key : ‖r⁻¹ • a - s⁻¹ • b‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, hx, hy, real_inner_smul_left, real_inner_smul_right]
    set t := c / (r * s) with ht
    have hct : c = t * (r * s) := by rw [ht]; field_simp
    have ht1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; exact hc
    have e1 : r⁻¹ * (s⁻¹ * c) = t := by rw [hct]; field_simp
    rw [e1, ← hrdef, ← hsdef, ← hcdef, hct]
    nlinarith [mul_nonneg (sub_nonneg.2 ht1) (by nlinarith : (0 : ℝ) ≤ r * s - 1), sq_nonneg (r - s)]
  have h0 : 0 ≤ ‖a - b‖ := norm_nonneg _
  nlinarith [norm_nonneg (r⁻¹ • a - s⁻¹ • b)]

/-- **Rodrigues box lemma.** For quaternions `a`, `b` of norm at least one (for Rodrigues vectors,
`a = 1 + p`, `b = 1 + p₀` with `p, p₀` pure, so `‖a - b‖ = ‖p - p₀‖`), the rotations by the unit
quaternions `â = a/‖a‖` and `b̂ = b/‖b‖` move any `x` by at most `2 ‖a - b‖ ‖x‖`. -/
theorem box_disp {a b : ℍ} (ha : 1 ≤ ‖a‖) (hb : 1 ≤ ‖b‖) (x : ℍ) :
    ‖(‖a‖⁻¹ • a) * x * star (‖a‖⁻¹ • a) - (‖b‖⁻¹ • b) * x * star (‖b‖⁻¹ • b)‖
      ≤ 2 * ‖a - b‖ * ‖x‖ := by
  have hu : ‖‖a‖⁻¹ • a‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
  have hv : ‖‖b‖⁻¹ • b‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
  calc _ ≤ 2 * ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ * ‖x‖ := rot_disp _ _ x hu hv
    _ ≤ 2 * ‖a - b‖ * ‖x‖ := by
        have := unit_proj_lip ha hb
        have hx := norm_nonneg x
        nlinarith

theorem one_le_norm_of_re {a : ℍ} (h : a.re = 1) : 1 ≤ ‖a‖ := by
  have h1 : Quaternion.normSq a = ‖a‖ * ‖a‖ := Quaternion.normSq_eq_norm_mul_self a
  have h2 : Quaternion.normSq a = a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 :=
    Quaternion.normSq_def' a
  rw [h] at h2
  have hn := norm_nonneg a
  nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK]

/-- **Rodrigues boxes.** -/
theorem rodrigues_box {p p₀ : ℍ} (hp : p.re = 0) (hp₀ : p₀.re = 0) {d : ℝ} (hd : ‖p - p₀‖ ≤ d)
    (x : ℍ) :
    ‖(‖1 + p‖⁻¹ • (1 + p)) * x * star (‖1 + p‖⁻¹ • (1 + p))
      - (‖1 + p₀‖⁻¹ • (1 + p₀)) * x * star (‖1 + p₀‖⁻¹ • (1 + p₀))‖ ≤ 2 * d * ‖x‖ := by
  have ha : 1 ≤ ‖1 + p‖ := one_le_norm_of_re (by simp [hp])
  have hb : 1 ≤ ‖1 + p₀‖ := one_le_norm_of_re (by simp [hp₀])
  have e : (1 + p) - (1 + p₀) = p - p₀ := by abel
  have h := box_disp ha hb x
  rw [e] at h
  have hx := norm_nonneg x
  nlinarith

end LaueBox

open LauePhantom in
#print axioms twin_explained
open LauePhantom in
#print axioms union_explained
open LauePhantom in
#print axioms planes_card
open LauePhantom in
#print axioms off_planes
open LauePhantom in
#print axioms counts_P20
open LauePhantom in
#print axioms counts_I20
open LauePhantom in
#print axioms counts_F20
open LauePhantom in
#print axioms counts_P50
open LauePhantom in
#print axioms counts_I50
open LauePhantom in
#print axioms counts_F50
open LauePhantom in
#print axioms counts_P100
open LauePhantom in
#print axioms counts_I100
open LauePhantom in
#print axioms counts_F100
open LauePhantom in
#print axioms lines_complete
open LauePhantom in
#print axioms test_iff
open LaueCert in
#print axioms certificate_sound
open LaueCert in
#print axioms outside_of_score
open LaueCert in
#print axioms cell_of_trace
#print axioms LaueBox.box_disp
#print axioms LaueBox.rodrigues_box
