import Mathlib

/-!
The two examples are sets in ordinary Euclidean space. Search for
`planar_euclidean_shells` and `spatial_euclidean_shells` for the geometric
statements, and `noncongruent` for the triangle obstructions. Intermediate
integer-coordinate counts distinguish every ordered source/target occurrence.
PROOF.md gives the coordinates, normalization, and the short geometric proofs.
-/

namespace ThreeSitePdf
abbrev Grid := ℤ × ℤ
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def A : Fin 3 → Grid := ![(0,0), (0,2), (1,5)]
def B : Fin 3 → Grid := ![(0,0), (0,-2), (5,-1)]

def sameClass (u v : Grid) : Prop := u.1 % 8 = v.1 % 8 ∧ u.2 % 8 = v.2 % 8
def q (u : Grid) : ℤ := u.1^2 + u.2^2
def fiber (M : Fin 3 → Grid) (i j : Fin 3) (t : ℝ) :=
  {u : Grid // sameClass u (M j - M i) ∧ (q u : ℝ) = t}

/-- Three times the per-site shell count, with the center included. -/
noncomputable def total (M : Fin 3 → Grid) (t : ℝ) : ℕ :=
  ∑ i, ∑ j, Nat.card (fiber M i j t)

theorem coset_criterion (M N : Fin 3 → Grid)
    (e : Fin 3 → Fin 3 → Grid ≃ Grid)
    (hclass : ∀ i j u, sameClass u (M j - M i) ↔ sameClass (e i j u) (N j - N i))
    (hnorm : ∀ i j u, q (e i j u) = q u) (t : ℝ) :
    total M t = total N t := by
  unfold total
  congr 1
  funext i
  congr 1
  funext j
  apply Nat.card_congr
  apply (e i j).subtypeEquiv
  intro u
  simp only [hnorm, ← hclass]

def negBoth : Grid ≃ Grid where
  toFun u := (-u.1,-u.2)
  invFun u := (-u.1,-u.2)
  left_inv _ := by simp
  right_inv _ := by simp

def rot : Grid ≃ Grid where
  toFun u := (u.2,-u.1)
  invFun u := (-u.2,u.1)
  left_inv _ := by simp
  right_inv _ := by simp

def motion (i j : Fin 3) : Grid ≃ Grid :=
  if i = j then Equiv.refl _
  else if i ≠ 2 ∧ j ≠ 2 then negBoth
  else if i = 0 ∨ j = 0 then rot else rot.symm

theorem planar_all_shells (t : ℝ) : total A t = total B t := by
  apply coset_criterion A B motion
  · intro i j ⟨x,y⟩
    fin_cases i <;> fin_cases j <;>
      norm_num [motion, A, B, negBoth, rot, sameClass, Prod.fst_sub, Prod.snd_sub] <;> omega
  · intro i j ⟨x,y⟩
    fin_cases i <;> fin_cases j <;> norm_num [motion,q,negBoth,rot] <;> ring

def point (u : Grid) : Plane := WithLp.toLp 2 ![(u.1 : ℝ), (u.2 : ℝ)]
def pattern (M : Fin 3 → Grid) : Set Plane :=
  {p | ∃ u : Grid, (∃ i, sameClass u (M i)) ∧ point u = p}

theorem distance_formula (u v : Grid) :
    dist (point u) (point v) ^ 2 = (q (u - v) : ℝ) := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [point,q]

private theorem inA {u : Grid} (h : ∃ i, sameClass u (A i)) :
    (u.1 % 8 = 0 ∧ (u.2 % 8 = 0 ∨ u.2 % 8 = 2)) ∨
    (u.1 % 8 = 1 ∧ u.2 % 8 = 5) := by
  obtain ⟨i,hi⟩ := h
  fin_cases i <;> norm_num [A,sameClass] at hi <;> omega

private theorem short_bounds {x y : ℤ} (h : x^2+y^2 ≤ 10) :
    -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3 := by
  constructor
  · by_contra! h'; have := Int.le_sub_one_of_lt h'; nlinarith [sq_nonneg y, mul_nonneg (show 0 ≤ -4-x by omega) (show 0 ≤ -x+4 by omega)]
  constructor
  · by_contra! h'; nlinarith [sq_nonneg y, mul_nonneg (show 0 ≤ x-4 by omega) (show 0 ≤ x+4 by omega)]
  constructor
  · by_contra! h'; nlinarith [sq_nonneg x, mul_nonneg (show 0 ≤ -4-y by omega) (show 0 ≤ -y+4 by omega)]
  · by_contra! h'; nlinarith [sq_nonneg x, mul_nonneg (show 0 ≤ y-4 by omega) (show 0 ≤ y+4 by omega)]

private theorem edge4 {x y : ℤ} (h : x^2+y^2 = 4) :
    (x=0 ∧ (y=2 ∨ y= -2)) ∨ ((x=2 ∨ x= -2) ∧ y=0) := by
  obtain ⟨a,b,c,d⟩ := short_bounds (show x^2+y^2 ≤ 10 by omega)
  interval_cases x <;> interval_cases y <;> norm_num at *

private theorem no_triangle (u v w : Grid)
    (hu : ∃ i, sameClass u (A i)) (hv : ∃ i, sameClass v (A i))
    (hw : ∃ i, sameClass w (A i))
    (h : q (v-u) = 4) (h₁ : q (w-u) = 10) (h₂ : q (w-v) = 10) : False := by
  obtain ⟨ux,uy⟩ := u
  obtain ⟨vx,vy⟩ := v
  obtain ⟨wx,wy⟩ := w
  have a := inA hu
  have b := inA hv
  have c := inA hw
  simp only [q, Prod.fst_sub, Prod.snd_sub] at h h₁ h₂
  simp only at a b c
  have e := edge4 h
  have hx : vx = ux := by omega
  subst vx
  have hy : vy = uy+2 ∨ vy = uy-2 := by omega
  have mid : 2*wy = uy+vy := by rcases hy with h'|h' <;> rw [h'] at h₂ ⊢ <;> nlinarith only [h₁,h₂]
  have sq : (wx-ux)^2 = 9 := by
    rcases hy with h'|h'
    · have hh : wy = uy+1 := by omega
      rw [hh] at h₁
      nlinarith
    · have hh : wy = uy-1 := by omega
      rw [hh] at h₁
      nlinarith
  have dx : wx-ux = 3 ∨ wx-ux = -3 := by
    have : (wx-ux-3)*(wx-ux+3) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h'|h' <;> omega
  omega

theorem planar_noncongruent : ¬ ∃ f : Plane ≃ᵢ Plane, f '' pattern A = pattern B := by
  rintro ⟨f,hf⟩
  have pull (u : Grid) (hu : ∃ i, sameClass u (B i)) :
      ∃ v : Grid, (∃ j, sameClass v (A j)) ∧ f (point v) = point u := by
    have h : point u ∈ f '' pattern A := hf ▸ ⟨u,hu,rfl⟩
    obtain ⟨_,⟨v,hv,rfl⟩,he⟩ := h
    exact ⟨v,hv,he⟩
  obtain ⟨u,hu,eu⟩ := pull (0,0) ⟨0, by norm_num [sameClass,B]⟩
  obtain ⟨v,hv,ev⟩ := pull (0,-2) ⟨1, by norm_num [sameClass,B]⟩
  obtain ⟨w,hw,ew⟩ := pull (-3,-1) ⟨2, by norm_num [sameClass,B]⟩
  have keep {i j i' j' : Grid} (hi : f (point i) = point i') (hj : f (point j) = point j') :
      q (i-j) = q (i'-j') := by
    have hh := congrArg (fun x : ℝ => x^2) (f.dist_eq (point i) (point j))
    rw [hi,hj] at hh
    change dist (point i') (point j')^2 = dist (point i) (point j)^2 at hh
    rw [distance_formula,distance_formula] at hh
    exact_mod_cast hh.symm
  exact no_triangle u v w hu hv hw (keep ev eu) (keep ew eu) (keep ew ev)

#print axioms coset_criterion
#print axioms planar_all_shells
#print axioms planar_noncongruent
end ThreeSitePdf

namespace SpatialPdf
abbrev Grid := ℤ × ℤ × ℤ
abbrev Space := EuclideanSpace ℝ (Fin 3)
def V : Grid := (1,2,8)
def W : Grid := (1,4,7)
def diag (n : ℤ) : Grid := (n,n,n)
def q (u : Grid) : ℤ := u.1^2 + u.2.1^2 + u.2.2^2
def sameClass (u v : Grid) : Prop :=
  u.1 % 12 = v.1 % 12 ∧ u.2.1 % 12 = v.2.1 % 12 ∧ u.2.2 % 12 = v.2.2 % 12

def coset (v u : Grid) : Prop := ∃ k : Fin 4, sameClass u (v + diag (3*k))
def point (p : Grid) : Space := WithLp.toLp 2 ![(p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)]
def pattern (v : Grid) : Set Space := {p | ∃ u, (coset 0 u ∨ coset v u) ∧ point u = p}

noncomputable def shell (v : Grid) (t : ℝ) :=
  Nat.card {u : Grid // sameClass u v ∧ (q u : ℝ) = t}
/-- Each shifted lattice is partitioned into four disjoint residues modulo 12. -/
noncomputable def count (v : Grid) (t : ℝ) :=
  ∑ k : Fin 4, (shell (diag (3*k)) t + shell (v + diag (3*k)) t)

private theorem shell_map (c d : Grid) (e : Grid ≃ Grid)
    (hc : ∀ u, sameClass u c ↔ sameClass (e u) d) (hq : ∀ u, q (e u) = q u) (t : ℝ) :
    shell c t = shell d t := by
  apply Nat.card_congr
  apply e.subtypeEquiv
  intro u
  simp only [← hc,hq]

def evenMap : Grid ≃ Grid where
  toFun u := (-u.2.1,u.1,-u.2.2)
  invFun u := (u.2.1,-u.1,-u.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

def oddMap : Grid ≃ Grid where
  toFun u := (-u.2.2,u.1,-u.2.1)
  invFun u := (u.2.1,-u.2.2,-u.1)
  left_inv _ := by simp
  right_inv _ := by simp

theorem spatial_all_shells (t : ℝ) : count V t = count W t := by
  have matchRow (k : Fin 4) : shell (V + diag (3*k)) t =
      shell (W + diag (3*((k-1 : Fin 4) : ℤ))) t := by
    apply shell_map _ _ (if k.val % 2 = 0 then evenMap else oddMap)
    · intro ⟨x,y,z⟩
      fin_cases k <;> norm_num [V,W,evenMap,oddMap,sameClass,diag,Fin.sub_def] <;> omega
    · intro ⟨x,y,z⟩
      split <;> simp [evenMap,oddMap,q] <;> ring
  unfold count
  simp only [Finset.sum_add_distrib]
  congr 1
  simp only [matchRow]
  exact Equiv.sum_comp (Equiv.subRight (1 : Fin 4)) (fun k : Fin 4 => shell (W + diag (3*k)) t)

#print axioms spatial_all_shells

private def signature (u : Grid) : ℤ × ℤ :=
  ((u.2.1-u.1)%12,(u.2.2-u.1)%12)

private theorem site_signature {u : Grid} (h : coset 0 u ∨ coset V u) :
    signature u = (0,0) ∨ signature u = (1,7) := by
  rcases h with ⟨k,h⟩ | ⟨k,h⟩
  · left
    simp [signature, sameClass,diag] at *
    omega
  · right
    simp [signature, sameClass,diag,V] at *
    omega

private theorem possible {u v : Grid}
    (hu : coset 0 u ∨ coset V u) (hv : coset 0 v ∨ coset V v) :
    signature (v-u) = (0,0) ∨ signature (v-u) = (1,7) ∨ signature (v-u) = (11,5) := by
  have a := site_signature hu
  have b := site_signature hv
  simp only [signature,Prod.mk.injEq,Prod.fst_sub,Prod.snd_sub] at *
  omega

private def centered (x : Fin 11) : ℤ := x.val-5

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem small_box : ∀ i j k : Fin 11,
    let u : Grid := (centered i,centered j,centered k)
    (signature u = (0,0) ∨ signature u = (1,7) ∨ signature u = (11,5)) →
    (q u = 21 → u = (1,2,-4) ∨ u = (-1,-2,4)) ∧
    (q u = 27 → u = (3,3,3) ∨ u = (-3,-3,-3)) := by decide +kernel

private theorem center_exists {x : ℤ} (h : x^2 ≤ 27) : ∃ i : Fin 11, centered i = x := by
  have a : -5 ≤ x := by
    by_contra! ha
    nlinarith [mul_nonneg (show 0 ≤ -6-x by omega) (show 0 ≤ 6-x by omega)]
  have b : x ≤ 5 := by
    by_contra! hb
    nlinarith [mul_nonneg (show 0 ≤ x-6 by omega) (show 0 ≤ x+6 by omega)]
  exact ⟨⟨(x+5).toNat,by omega⟩,by simp [centered]; omega⟩

private theorem small_edges {u v : Grid} (hu : coset 0 u ∨ coset V u)
    (hv : coset 0 v ∨ coset V v) (bound : q (v-u) ≤ 27) :
    (q (v-u) = 21 → v-u = (1,2,-4) ∨ v-u = (-1,-2,4)) ∧
    (q (v-u) = 27 → v-u = (3,3,3) ∨ v-u = (-3,-3,-3)) := by
  have hs := possible hu hv
  generalize he : v-u = d at *
  obtain ⟨x,y,z⟩ := d
  simp only [q] at bound
  obtain ⟨i,hi⟩ := center_exists (show x^2 ≤ 27 by nlinarith [sq_nonneg y,sq_nonneg z])
  obtain ⟨j,hj⟩ := center_exists (show y^2 ≤ 27 by nlinarith [sq_nonneg x,sq_nonneg z])
  obtain ⟨k,hk⟩ := center_exists (show z^2 ≤ 27 by nlinarith [sq_nonneg x,sq_nonneg y])
  subst x; subst y; subst z
  exact small_box i j k hs

private theorem no_triangle {u v w : Grid}
    (hu : coset 0 u ∨ coset V u) (hv : coset 0 v ∨ coset V v)
    (hw : coset 0 w ∨ coset V w)
    (h₁ : q (v-u) = 27) (h₂ : q (w-u) = 21) (h₃ : q (w-v) = 30) : False := by
  have a := (small_edges hu hv (by omega)).2 h₁
  have b := (small_edges hu hw (by omega)).1 h₂
  rw [show w-v = (w-u)-(v-u) by abel] at h₃
  rcases a with ha|ha <;> rcases b with hb|hb <;> rw [ha,hb] at h₃ <;> revert h₃ <;> decide

theorem spatial_noncongruent : ¬ ∃ f : Space ≃ᵢ Space, f '' pattern V = pattern W := by
  rintro ⟨f,hf⟩
  have pull (u : Grid) (hu : coset 0 u ∨ coset W u) :
      ∃ v : Grid, (coset 0 v ∨ coset V v) ∧ f (point v) = point u := by
    have h : point u ∈ f '' pattern V := hf ▸ ⟨u,hu,rfl⟩
    obtain ⟨_,⟨v,hv,rfl⟩,he⟩ := h
    exact ⟨v,hv,he⟩
  obtain ⟨u,hu,eu⟩ := pull (0,0,0) (.inl ⟨0,by norm_num [sameClass,diag]⟩)
  obtain ⟨v,hv,ev⟩ := pull (3,3,3) (.inl ⟨1,by norm_num [sameClass,diag]⟩)
  obtain ⟨w,hw,ew⟩ := pull (-2,1,4) (.inr ⟨3,by norm_num [sameClass,diag,W]⟩)
  have formula (i j : Grid) : dist (point i) (point j)^2 = (q (i-j) : ℝ) := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [point,q]
  have keep {i j i' j' : Grid} (hi : f (point i) = point i') (hj : f (point j) = point j') :
      q (i-j) = q (i'-j') := by
    have hh := congrArg (fun x : ℝ => x^2) (f.dist_eq (point i) (point j))
    rw [hi,hj] at hh
    change dist (point i') (point j')^2 = dist (point i) (point j)^2 at hh
    rw [formula,formula] at hh
    exact_mod_cast hh.symm
  exact no_triangle hu hv hw (keep ev eu) (keep ew eu) (keep ew ev)

#print axioms spatial_noncongruent
end SpatialPdf

namespace ThreeSitePdf
private theorem point_add (u v : Grid) : point (u+v) = point u + point v := by
  ext i
  fin_cases i <;> simp [point]

private theorem point_inj {u v : Grid} (h : point u = point v) : u = v := by
  have h₀ := congrArg (fun x : Plane => x 0) h
  have h₁ := congrArg (fun x : Plane => x 1) h
  simp [point] at h₀ h₁
  exact Prod.ext h₀ h₁

private theorem grid_mem (M : Fin 3 → Grid) (u : Grid) :
    point u ∈ pattern M ↔ ∃ i, sameClass u (M i) := by
  constructor
  · rintro ⟨v,hv,he⟩
    exact point_inj he ▸ hv
  · exact fun h => ⟨u,h,rfl⟩

/-- All translations taking every site to a site are square-cell translations. -/
theorem planar_periods (M : Fin 3 → Grid) (hM : M = A ∨ M = B) (p : Plane) :
    (∀ x ∈ pattern M, x+p ∈ pattern M) ↔
      ∃ u : Grid, sameClass u 0 ∧ point u = p := by
  constructor
  · intro h
    have hsite (i : Fin 3) : point (M i) ∈ pattern M :=
      (grid_mem _ _).2 ⟨i,rfl,rfl⟩
    have hz : point (M 0) = 0 := by rcases hM with rfl|rfl <;> ext i <;> fin_cases i <;> simp [A,B,point]
    obtain ⟨u,⟨i,hi⟩,eu⟩ := h _ (hsite 0)
    rw [hz,zero_add] at eu
    subst p
    have valid (j : Fin 3) := (grid_mem M (M j + u)).1 (point_add _ _ ▸ h _ (hsite j))
    obtain ⟨j,hj⟩ := valid 1
    obtain ⟨k,hk⟩ := valid 2
    refine ⟨u,?_,rfl⟩
    rcases hM with rfl|rfl <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [A,B,sameClass] at hi hj hk ⊢ <;> omega
  · rintro ⟨u,hu,rfl⟩ _ ⟨v,⟨i,hi⟩,rfl⟩
    rw [← point_add,grid_mem]
    exact ⟨i,by simp [sameClass] at hu hi ⊢; omega⟩

#print axioms planar_periods
end ThreeSitePdf

namespace SpatialPdf
/-- Twice the shift lies outside the period lattice in both two-site presentations. -/
theorem spatial_genuine (v : Grid) (h : v = V ∨ v = W) : ¬ coset 0 (v+v) := by
  rintro ⟨k,hk⟩
  rcases h with rfl|rfl <;> fin_cases k <;> norm_num [sameClass,diag,V,W] at hk
#print axioms spatial_genuine
end SpatialPdf

/-- Count a shell by a disjoint finite list of labels and an injective coordinate map. -/
private theorem count_partition {I G X : Type*} [Fintype I] (label : I → G → Prop)
    (S : X → Prop) (p : G → X) (hp : Function.Injective p)
    (hfinite : ∀ i, Finite {g // label i g})
    (unique : ∀ i j g, label i g → label j g → i = j)
    (cover : ∀ x, S x ↔ ∃ i g, label i g ∧ p g = x) :
    Nat.card {x // S x} = ∑ i, Nat.card {g // label i g} := by
  classical
  let f : (Σ i, {g // label i g}) → {x // S x} :=
    fun ⟨i,g⟩ => ⟨p g,(cover _).2 ⟨i,g,g.property,rfl⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨i,g,hg⟩ ⟨j,k,hk⟩ he
      have he' : p g = p k := congrArg Subtype.val he
      obtain rfl := hp he'
      obtain rfl := unique i j g hg hk
      rfl
    · rintro ⟨x,hx⟩
      obtain ⟨i,g,hg,rfl⟩ := (cover _).1 hx
      exact ⟨⟨i,g,hg⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij)).symm.trans Nat.card_sigma

private theorem sq_bound {x n : ℤ} (h : x^2 ≤ n) : x ∈ Set.Icc (-n-1) (n+1) := by
  constructor <;> nlinarith [sq_nonneg (2*x-1),sq_nonneg (2*x+1)]

namespace ThreeSitePdf

/-- The literal Euclidean per-center shell; averaging its cardinalities gives the PDF. -/
def physicalShell (M : Fin 3 → Grid) (i : Fin 3) (t : ℝ) : Set Plane :=
  {p | p ∈ pattern M ∧ dist p (point (M i))^2 = t}

private theorem sum_eq_shell (M : Fin 3 → Grid) (hm : M=A ∨ M=B) (i : Fin 3) (t : ℝ) :
    Nat.card (physicalShell M i t) = ∑ j, Nat.card (fiber M i j t) := by
  let label (j : Fin 3) (u : Grid) := sameClass u (M j-M i) ∧ (q u : ℝ) = t
  apply count_partition label (fun x => x ∈ physicalShell M i t) (fun u => point (u+M i))
  · intro u v h
    exact add_right_cancel (point_inj h)
  · intro j
    obtain ⟨n,hn⟩ := exists_int_gt t
    have hf : {u | label j u}.Finite := by
      refine ((Set.finite_Icc (-n-1) (n+1)).prod (Set.finite_Icc (-n-1) (n+1))).subset ?_
      rintro ⟨x,y⟩ ⟨_,he⟩
      have hh : q (x,y) < n := by exact_mod_cast he ▸ hn
      change x^2+y^2 < n at hh
      exact ⟨sq_bound (by nlinarith [sq_nonneg y]),sq_bound (by nlinarith [sq_nonneg x])⟩
    exact hf.to_subtype
  · intro j k u ⟨hj,_⟩ ⟨hk,_⟩
    have hz : sameClass (M j) (M k) := by
      simp only [sameClass,Prod.fst_sub,Prod.snd_sub] at *
      omega
    rcases hm with rfl|rfl <;> fin_cases j <;> fin_cases k <;> norm_num [sameClass,A,B] at *
  · intro x
    constructor
    · rintro ⟨⟨v,⟨j,hj⟩,rfl⟩,hd⟩
      refine ⟨j,v-M i,⟨?_,(distance_formula ..).symm.trans hd⟩,by simp⟩
      simp only [sameClass,Prod.fst_sub,Prod.snd_sub] at *
      omega
    · rintro ⟨j,u,⟨hc,hd⟩,rfl⟩
      refine ⟨(grid_mem _ _).2 ⟨j,?_⟩,by simpa [distance_formula] using hd⟩
      simp only [sameClass,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at *
      omega

theorem planar_euclidean_shells (t : ℝ) :
    ∑ i, Nat.card (physicalShell A i t) = ∑ i, Nat.card (physicalShell B i t) := by
  simp only [sum_eq_shell A (.inl rfl),sum_eq_shell B (.inr rfl)]
  exact planar_all_shells t

#print axioms planar_euclidean_shells
end ThreeSitePdf

namespace SpatialPdf
def physicalShell (v : Grid) (t : ℝ) : Set Space :=
  {p | p ∈ pattern v ∧ ‖p‖^2 = t}

private def row (v : Grid) (i : Fin 4 × Bool) :=
  (if i.2 then v else 0) + diag (3*(i.1 : ℤ))

private theorem row_unique (v : Grid) (hv : v = V ∨ v = W) (i j : Fin 4 × Bool)
    (u : Grid) (hi : sameClass u (row v i)) (hj : sameClass u (row v j)) : i = j := by
  obtain ⟨k,b⟩ := i
  obtain ⟨l,c⟩ := j
  have hx := hi.1.symm.trans hj.1
  have he : v.1 = 1 := by rcases hv with rfl|rfl <;> rfl
  cases b <;> cases c <;> simp [row,diag,he] at hx ⊢ <;> omega

private theorem point_inj {u v : Grid} (h : point u = point v) : u = v := by
  have a := congrArg (fun x : Space => x 0) h
  have b := congrArg (fun x : Space => x 1) h
  have c := congrArg (fun x : Space => x 2) h
  simp [point] at a b c
  exact Prod.ext a (Prod.ext b c)

private theorem sum_eq_shell (v : Grid) (hv : v = V ∨ v = W) (t : ℝ) :
    Nat.card (physicalShell v t) = count v t := by
  let label (i : Fin 4 × Bool) (u : Grid) := sameClass u (row v i) ∧ (q u : ℝ) = t
  have hn (u : Grid) : ‖point u‖^2 = (q u : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    simp [point,q]
  calc
    _ = ∑ i, Nat.card {g // label i g} := by
      apply count_partition label (fun x => x ∈ physicalShell v t) point (fun _ _ h => point_inj h)
      · intro i
        obtain ⟨n,hn'⟩ := exists_int_gt t
        have box := Set.finite_Icc (-n-1) (n+1)
        have hf : {u | label i u}.Finite := by
          refine (box.prod (box.prod box)).subset ?_
          rintro ⟨x,y,z⟩ ⟨_,he⟩
          have hh : q (x,y,z) < n := by exact_mod_cast he ▸ hn'
          change x^2+y^2+z^2 < n at hh
          exact ⟨sq_bound (by nlinarith [sq_nonneg y,sq_nonneg z]),
            sq_bound (by nlinarith [sq_nonneg x,sq_nonneg z]),
            sq_bound (by nlinarith [sq_nonneg x,sq_nonneg y])⟩
        exact hf.to_subtype
      · intro i j u hi hj
        exact row_unique v hv i j u hi.1 hj.1
      · intro p
        constructor
        · rintro ⟨⟨u,hu,rfl⟩,he⟩
          rw [hn] at he
          rcases hu with ⟨k,h⟩|⟨k,h⟩
          · exact ⟨(k,false),u,⟨h,he⟩,rfl⟩
          · exact ⟨(k,true),u,⟨h,he⟩,rfl⟩
        · rintro ⟨⟨k,b⟩,u,⟨hc,he⟩,rfl⟩
          refine ⟨⟨u,?_,rfl⟩,(hn u).trans he⟩
          cases b
          · exact .inl ⟨k,hc⟩
          · exact .inr ⟨k,hc⟩
    _ = count v t := by
      change ∑ i : Fin 4 × Bool, shell (row v i) t = _
      simp [Fintype.sum_prod_type, row, count, add_comm]

theorem spatial_euclidean_shells (t : ℝ) :
    Nat.card (physicalShell V t) = Nat.card (physicalShell W t) := by
  rw [sum_eq_shell V (.inl rfl),sum_eq_shell W (.inr rfl),spatial_all_shells]
#print axioms spatial_euclidean_shells
end SpatialPdf

namespace SpatialPdf
/-- Arithmetic membership in one of the four residues of a translated primitive lattice. -/
private theorem coset_iff (v u : Grid) :
    coset v u ↔ (u.1-v.1)%3=0 ∧
      (u.2.1-v.2.1-(u.1-v.1))%12=0 ∧ (u.2.2-v.2.2-(u.1-v.1))%12=0 := by
  constructor
  · rintro ⟨k,h⟩
    simp only [sameClass,diag,Prod.fst_add,Prod.snd_add] at h
    omega
  · intro h
    let k : Fin 4 := ⟨((u.1-v.1)/3%4).toNat,by omega⟩
    refine ⟨k,?_⟩
    simp only [sameClass,diag,Prod.fst_add,Prod.snd_add,k]
    omega

private theorem point_sub (u v : Grid) : point (u-v) = point u - point v := by
  ext i
  fin_cases i <;> simp [point]

private theorem point_add (u v : Grid) : point (u+v) = point u + point v := by
  ext i
  fin_cases i <;> simp [point]

private theorem grid_mem (v u : Grid) :
    point u ∈ pattern v ↔ coset 0 u ∨ coset v u := by
  constructor
  · rintro ⟨z,hz,he⟩
    exact point_inj he ▸ hz
  · exact fun h => ⟨u,h,rfl⟩

theorem spatial_periods (v : Grid) (hv : v=V ∨ v=W) (p : Space) :
    (∀ x ∈ pattern v, x+p ∈ pattern v) ↔ ∃ u : Grid, coset 0 u ∧ point u = p := by
  constructor
  · intro h
    have hz : point 0 = 0 := by ext i; fin_cases i <;> simp [point]
    have h₀ := h (point 0) ((grid_mem v 0).2 (.inl ((coset_iff 0 0).2 (by decide))))
    rw [hz,zero_add] at h₀
    obtain ⟨u,hu,rfl⟩ := h₀
    refine ⟨u,?_,rfl⟩
    have h₁ := h (point v) ((grid_mem v v).2 (.inr ((coset_iff v v).2 (by simp))))
    rw [← point_add,grid_mem] at h₁
    have first : v.1=1 := by rcases hv with rfl|rfl <;> rfl
    rcases hu with hL|hL
    · exact hL
    · simp only [coset_iff,Prod.fst_add,Prod.snd_add,first] at hL h₁
      rcases h₁ with h'|h' <;> simp at h' <;> omega
  · rintro ⟨u,hu,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [← point_add,grid_mem]
    simp [coset_iff] at hu hz ⊢
    omega

/-- Inversion through the shift midpoint matches the two centered environments. -/
theorem other_center (v : Grid) (t : ℝ) :
    Nat.card {p : Space // p ∈ pattern v ∧ dist p (point v)^2 = t} =
      Nat.card (physicalShell v t) := by
  have inv (p : Space) (h : p ∈ pattern v) : point v - p ∈ pattern v := by
    obtain ⟨u,hu,rfl⟩ := h
    rw [← point_sub,grid_mem]
    simp [coset_iff] at hu ⊢
    omega
  apply Nat.card_congr
  exact {
    toFun := fun ⟨p,h,he⟩ => ⟨point v-p,inv _ h,by simpa [dist_eq_norm,norm_sub_rev] using he⟩
    invFun := fun ⟨p,h,he⟩ => ⟨point v-p,inv _ h,by simpa [dist_eq_norm] using he⟩
    left_inv := by rintro ⟨p,h,he⟩; apply Subtype.ext; dsimp; abel
    right_inv := by rintro ⟨p,h,he⟩; apply Subtype.ext; dsimp; abel }

#print axioms spatial_periods
#print axioms other_center
end SpatialPdf
