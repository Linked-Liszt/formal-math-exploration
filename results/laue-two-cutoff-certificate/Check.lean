import Mathlib

namespace LaueCutoff
open Matrix
abbrev V := Fin 3 → ℝ
abbrev ZV := Fin 3 → ℤ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
def castV (h : ZV) : V := fun i => h i

structure Proper (R : Mat) : Prop where
  orth : R.transpose * R = 1
  det : R.det = 1

theorem preserves_dot {R : Mat} (r : Proper R) (x y : V) :
    (R *ᵥ x) ⬝ᵥ (R *ᵥ y) = x ⬝ᵥ y := by
  rw [← dotProduct_transpose_mulVec, mulVec_mulVec, r.orth, one_mulVec]
  exact dotProduct_comm _ _

private theorem cofactor_cross (R : Mat) (x y : V) :
    R.transpose *ᵥ ((R *ᵥ x) ⨯₃ (R *ᵥ y)) = R.det • (x ⨯₃ y) := by
  funext i
  fin_cases i <;> simp [mulVec, cross_apply, det_fin_three,
    dotProduct, Fin.sum_univ_three] <;> ring

theorem preserves_cross {R : Mat} (r : Proper R) (x y : V) :
    R *ᵥ (x ⨯₃ y) = (R *ᵥ x) ⨯₃ (R *ᵥ y) := by
  have h := congrArg (R.mulVec) (cofactor_cross R x y)
  have ort : R * R.transpose = 1 := mul_eq_one_comm.mp r.orth
  simpa [mulVec_mulVec, ort, r.det] using h.symm

def frame (x y : V) : Mat := (Matrix.of ![x,y,x ⨯₃ y])ᵀ

private theorem frame_image {R : Mat} (r : Proper R) (x y : V) :
    R * frame x y = frame (R *ᵥ x) (R *ᵥ y) := by
  ext i j
  fin_cases j
  · rfl
  · rfl
  · exact congrFun (preserves_cross r x y) i

/-- The source cross product supplies the oriented third column. Both vector
signs and the unit-length scaling have already been chosen by the caller. -/
theorem two_oriented_matches {R S : Mat} (r : Proper R) (s : Proper S)
    {x y : V} (indep : (frame x y).det ≠ 0)
    (hx : R *ᵥ x = S *ᵥ x) (hy : R *ᵥ y = S *ᵥ y) : R = S := by
  let _ := Matrix.invertibleOfIsUnitDet (frame x y) (isUnit_iff_ne_zero.mpr indep)
  apply Matrix.mul_left_injective_of_invertible (frame x y)
  change R * frame x y = S * frame x y
  rw [frame_image r, frame_image s, hx, hy]

/-- The image of a finite list in a space of distinct line labels. -/
noncomputable def lineSet {α : Type*} (A : Finset ZV) (label : ZV → α) : Finset α :=
  by classical exact A.image label

noncomputable def score {α : Type*} (pred obs : Finset α) := by
  classical exact (pred ∩ obs).card

/-- Unsigned projective coordinates, normalized at the first nonzero entry. -/
noncomputable def lineKey (v : V) : V :=
  (if v 0 ≠ 0 then v 0 else if v 1 ≠ 0 then v 1 else v 2)⁻¹ • v

noncomputable def indexLines (R : Mat) (A : Finset ZV) : Finset V :=
  lineSet A (fun h => lineKey (R *ᵥ castV h))

noncomputable def indexScore (R : Mat) (A B : Finset ZV) : ℕ :=
  score (indexLines R A) (indexLines 1 B)

theorem certificate {α : Type*} (pred obs truth extra : Finset α)
    {Good : Prop} {B b : ℕ} (tab : ¬ Good → score pred truth ≤ B)
    (cover : ∀ x ∈ obs, x ∈ truth ∨ x ∈ extra) (budget : extra.card ≤ b)
    (pass : B + b < score pred obs) : Good := by
  classical
  by_contra wrong
  have inc : pred ∩ obs ⊆ (pred ∩ truth) ∪ extra := by
    intro x hx
    obtain ⟨hp,ho⟩ := Finset.mem_inter.mp hx
    rcases cover x ho with ht | he
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hp,ht⟩)
    · exact Finset.mem_union_right _ he
  have h := (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
  exact (Nat.not_lt_of_ge (h.trans (Nat.add_le_add (tab wrong) budget))) pass

/-- Exact lab observations are normalized unsigned line labels in true coordinates. -/
theorem index_certificate (R : Mat) (r : Proper R) (A B : Finset ZV)
    (obs extra : Finset V) (Good : Mat → Prop) (bound b : ℕ)
    (tab : ∀ Q, Proper Q → ¬ Good Q → indexScore Q A B ≤ bound)
    (cover : ∀ x ∈ obs, x ∈ indexLines 1 B ∨ x ∈ extra)
    (budget : extra.card ≤ b) (pass : bound+b < score (indexLines R A) obs) : Good R :=
  certificate (indexLines R A) obs (indexLines 1 B) extra (tab R r) cover budget pass

-- A small unequal-cutoff instance. F(3) consists of the four body diagonals.
-- F(4) adds the three axes via their second harmonic.
def diag : Fin 4 → ZV := ![![1,1,1], ![1,1,-1], ![1,-1,1], ![1,-1,-1]]
def target : Fin 7 → ZV := ![diag 0,diag 1,diag 2,diag 3,![1,0,0],![0,1,0],![0,0,1]]
def signedTarget (k : Fin 7) (b : Bool) : ZV := if b then -(target k) else target k

def Fits (R : Mat) (i : Fin 4) : Prop :=
  ∃ k b, ∃ t : ℝ, 0 < t ∧ R *ᵥ castV (diag i) = t • castV (signedTarget k b)

noncomputable def smallHits (R : Mat) : Finset (Fin 4) := by
  classical exact Finset.univ.filter (Fits R)

def Cubic (R : Mat) : Prop := ∀ i j, R i j = 0 ∨ R i j = 1 ∨ R i j = -1

-- Signed permutations are presented by their row permutations and signs.
def perm : Fin 6 → (Fin 3 → Fin 3) :=
  ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]
def coord (p : Fin 6) (b : Fin 8) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => if perm p i = j then (if b.val.testBit i.val then -1 else 1) else 0

set_option backward.isDefEq.respectTransparency false in
private theorem perm_props : ∀ p b, (∀ i j, ((coord p b)ᵀ * coord p b) i j = (1 : Matrix (Fin 3) (Fin 3) ℤ) i j) ∧
    ∀ i j, coord p b i j = 0 ∨ coord p b i j = 1 ∨ coord p b i j = -1 := by
  intro p b
  constructor
  · revert p b
    decide +kernel
  · revert p b
    decide +kernel

def GramOK (x y k l : ZV) : Prop :=
  (x ⬝ᵥ y)^2 * (k ⬝ᵥ k) * (l ⬝ᵥ l) =
  (k ⬝ᵥ l)^2 * (x ⬝ᵥ x) * (y ⬝ᵥ y) ∧ 0 < (x ⬝ᵥ y) * (k ⬝ᵥ l)
instance (x y k l : ZV) : Decidable (GramOK x y k l) := by unfold GramOK; infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem smallFrames : ∀ i j : Fin 4, i ≠ j → ∀ k l : Fin 7, ∀ b c : Bool,
    GramOK (diag i) (diag j) (signedTarget k b) (signedTarget l c) →
    ∃ p s, (coord p s).det = 1 ∧ coord p s *ᵥ diag i = signedTarget k b ∧
      coord p s *ᵥ diag j = signedTarget l c := by decide +kernel

private theorem mapVec (A : Matrix (Fin 3) (Fin 3) ℤ) (v : ZV) :
    (A.map (Int.castRingHom ℝ)) *ᵥ castV v = castV (A *ᵥ v) := by
  ext i
  simp [castV, mulVec, dotProduct]
private theorem dot_cast (v w : ZV) : castV v ⬝ᵥ castV w = ((v ⬝ᵥ w : ℤ) : ℝ) := by
  simp [castV, dotProduct]

private theorem small_indep (i j : Fin 4) (h : i ≠ j) :
    (frame (castV (diag i)) (castV (diag j))).det ≠ 0 := by
  unfold frame
  rw [Matrix.det_transpose]
  fin_cases i <;> fin_cases j <;>
    norm_num [frame, castV, diag, det_fin_three, cross_apply, Matrix.transpose_apply] at *

private theorem small_pair {R : Mat} (r : Proper R) {i j : Fin 4} (ij : i ≠ j)
    (hi : Fits R i) (hj : Fits R j) : Cubic R := by
  obtain ⟨k,b,t,ht,H⟩ := hi
  obtain ⟨l,c,u,hu,J⟩ := hj
  let x := diag i
  let y := diag j
  let K := signedTarget k b
  let L := signedTarget l c
  have scale (v w z d : ZV) (s a : ℝ)
      (h : R *ᵥ castV v = s • castV z) (h' : R *ᵥ castV w = a • castV d) :
      ((v ⬝ᵥ w : ℤ) : ℝ) = s * a * ((z ⬝ᵥ d : ℤ) : ℝ) := by
    have eq := preserves_dot r (castV v) (castV w)
    rw [h,h',smul_dotProduct,dotProduct_smul] at eq
    simp only [dot_cast, smul_eq_mul] at eq
    linarith
  have xx := scale x x K K t t H H
  have yy := scale y y L L u u J J
  have xy := scale x y K L t u H J
  have nz : x ⬝ᵥ y ≠ 0 := by
    have : ∀ a b, diag a ⬝ᵥ diag b ≠ 0 := by decide +kernel
    exact this i j
  have gram : GramOK x y K L := by
    constructor
    · apply Int.cast_injective (α := ℝ)
      push_cast
      rw [xx,yy,xy]
      ring
    · have nz' : (((K ⬝ᵥ L : ℤ) : ℝ)) ≠ 0 := by
        intro e
        rw [e,mul_zero] at xy
        exact nz (by exact_mod_cast xy)
      have pos := mul_pos (mul_pos ht hu) (sq_pos_of_ne_zero nz')
      have : 0 < ((x ⬝ᵥ y : ℤ) : ℝ) * ((K ⬝ᵥ L : ℤ) : ℝ) := by rw [xy]; nlinarith
      exact_mod_cast this
  obtain ⟨p,s,det,hx,hy⟩ := smallFrames i j ij k l b c gram
  let G := (coord p s).map (Int.castRingHom ℝ)
  have g : Proper G := by
    constructor
    · change ((coord p s).map _)ᵀ * (coord p s).map _ = 1
      rw [← Matrix.transpose_map, ← Matrix.map_mul]
      have orth : (coord p s)ᵀ * coord p s = 1 := Matrix.ext (perm_props p s).1
      simp [orth]
    · change ((coord p s).map _).det = _
      change ((Int.castRingHom ℝ).mapMatrix (coord p s)).det = 1
      rw [← RingHom.map_det, det]
      simp
  have gx : G *ᵥ castV x = castV K := by rw [mapVec, hx]
  have gy : G *ᵥ castV y = castV L := by rw [mapVec, hy]
  have nonzero (v : Fin 4) : 0 < ((diag v ⬝ᵥ diag v : ℤ) : ℝ) := by
    have n : ∀ a, diag a ⬝ᵥ diag a = 3 := by decide +kernel
    rw [n]; norm_num
  have unit (v z : ZV) (a : ℝ) (ha : 0 < a) (hv : 0 < ((v ⬝ᵥ v : ℤ) : ℝ))
      (e : G *ᵥ castV v = castV z) (f : ((v ⬝ᵥ v : ℤ) : ℝ) = a*a*((z ⬝ᵥ z : ℤ) : ℝ)) : a=1 := by
    have n := preserves_dot g (castV v) (castV v)
    rw [e,dot_cast,dot_cast] at n
    rw [n] at f
    have one : a*a=1 := by
      apply (mul_right_cancel₀ hv.ne')
      linarith
    nlinarith
  have ht1 := unit x K t ht (nonzero i) gx xx
  have hu1 := unit y L u hu (nonzero j) gy yy
  have eq := two_oriented_matches r g (small_indep i j ij)
    (by simpa [x,K,ht1,gx] using H : R *ᵥ castV x = G *ᵥ castV x)
    (by simpa [y,L,hu1,gy] using J : R *ᵥ castV y = G *ᵥ castV y)
  rw [eq]
  intro v w
  rcases (perm_props p s).2 v w with e|e|e
  · left; simp [G,e]
  · right; left; simp [G,e]
  · right; right; simp [G,e]

theorem small_upper (R : Mat) (r : Proper R) (wrong : ¬ Cubic R) :
    (smallHits R).card ≤ 1 := by
  by_contra! h
  obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp h
  simp only [smallHits, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact wrong (small_pair r ij hi hj)

noncomputable def twin : Mat := (1/3 : ℝ) • !![-1,2,2;2,-1,2;2,2,-1]
theorem small_maximum : (∀ R, Proper R → ¬ Cubic R → (smallHits R).card ≤ 1) ∧
    ∃ R, Proper R ∧ ¬ Cubic R ∧ (smallHits R).card = 1 := by
  refine ⟨small_upper, twin, ?_⟩
  have r : Proper twin := by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [twin, Matrix.mul_apply, Fin.sum_univ_three]
    · norm_num [twin, det_fin_three]
  have w : ¬ Cubic twin := by
    intro h
    have z := h 0 0
    norm_num [twin] at z
  have hit : Fits twin 0 := by
    refine ⟨0,false,1,by norm_num,?_⟩
    ext j; fin_cases j <;> norm_num [twin,castV,diag,signedTarget,target,mulVec,dotProduct,Fin.sum_univ_three]
  have mem : 0 ∈ smallHits twin := by simpa [smallHits] using hit
  exact ⟨r,w,Nat.le_antisymm (small_upper _ r w) (Finset.card_pos.mpr ⟨_,mem⟩)⟩

#print axioms two_oriented_matches
#print axioms certificate
#print axioms index_certificate
#print axioms small_maximum
end LaueCutoff
