import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/- A concrete CNJ-03 witness. All cardinality computations use kernel reduction. -/
namespace FreyerHenk

abbrev Space := Fin 3 → ℝ
abbrev Lattice := ℤ × ℤ × ℤ

def vertex : Fin 6 → Space :=
  ![![1,0,-6], ![-1,0,6], ![0,1,-6], ![0,-1,6], ![1,1,5], ![-1,-1,-5]]

noncomputable def P := convexHull ℝ (Set.range vertex)

/-- Coordinates in the three-generator basis, multiplied by the determinant. -/
def third (p : Space) := p 2 + 6 * p 0 + 6 * p 1
def first (p : Space) := 17 * p 0 - third p
def second (p : Space) := 17 * p 1 - third p
def body : Set Space := {p | |first p| + |second p| + |third p| ≤ 17}

private lemma weighted_abs (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a*x + b*y| ≤ a*|x| + b*|y| := by
  simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a*x) (b*y)

theorem hull_eq_body : P = body := by
  apply Set.Subset.antisymm
  · apply convexHull_min
    · rintro _ ⟨i,rfl⟩
      fin_cases i <;> norm_num [body, first, second, third, vertex]
    · intro x hx y hy a b ha hb hab
      change |first x| + |second x| + |third x| ≤ 17 at hx
      change |first y| + |second y| + |third y| ≤ 17 at hy
      change |first _| + |second _| + |third _| ≤ 17
      have lin (f : Space → ℝ) (hf : f = first ∨ f = second ∨ f = third) :
          f (a • x + b • y) = a*f x + b*f y := by
        rcases hf with rfl | rfl | rfl <;> simp [first, second, third] <;> ring
      rw [lin first (by simp), lin second (by simp), lin third (by simp)]
      linarith [weighted_abs a b (first x) (first y) ha hb,
        weighted_abs a b (second x) (second y) ha hb,
        weighted_abs a b (third x) (third y) ha hb,
        mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  · intro p hp
    change |first p| + |second p| + |third p| ≤ 17 at hp
    let a := first p
    let b := second p
    let c := third p
    let slack := 17 - |a| - |b| - |c|
    have hs : 0 ≤ slack := by dsimp [slack,a,b,c]; linarith
    let w : Fin 6 → ℝ := ![(|a|+a+slack)/34,(|a|-a+slack)/34,
      (|b|+b)/34,(|b|-b)/34,(|c|+c)/34,(|c|-c)/34]
    apply mem_convexHull_of_exists_fintype w vertex
    · intro i
      fin_cases i <;> simp [w] <;>
        linarith [le_abs_self a, neg_le_abs a, le_abs_self b, neg_le_abs b,
          le_abs_self c, neg_le_abs c]
    · simp [w,Fin.sum_univ_succ,slack]; ring
    · exact fun i => ⟨i,rfl⟩
    · ext j
      fin_cases j <;> simp [w,vertex,Fin.sum_univ_succ,slack,a,b,c,first,second,third] <;> ring

theorem origin_symmetric (p : Space) : -p ∈ P ↔ p ∈ P := by
  rw [hull_eq_body]
  have lin (f : Space → ℝ) (hf : f = first ∨ f = second ∨ f = third) : f (-p) = -(f p) := by
    rcases hf with rfl | rfl | rfl <;> simp [first, second, third] <;> ring
  change |first (-p)| + |second (-p)| + |third (-p)| ≤ 17 ↔ _
  simp [lin first (by simp), lin second (by simp), lin third (by simp), body]

/-- For k=0 this tests P; for k=1 this tests P+(1/3,2/3,0). -/
noncomputable def unshift (k : ℤ) (p : Lattice) : Space :=
  ![(p.1 : ℝ) - k/3, (p.2.1 : ℝ) - 2*k/3, (p.2.2 : ℝ)]

def test (k : ℤ) (p : Lattice) : Prop :=
  let x := 3*p.1-k
  let y := 3*p.2.1-2*k
  let c := 3*p.2.2+6*x+6*y
  |17*x-c| + |17*y-c| + |c| ≤ 51

instance (k : ℤ) (p : Lattice) : Decidable (test k p) :=
  inferInstanceAs (Decidable (_ ≤ _))

theorem membership (k : ℤ) (p : Lattice) : unshift k p ∈ P ↔ test k p := by
  rw [hull_eq_body]
  change |first _| + |second _| + |third _| ≤ 17 ↔ _
  have eqc : 3*third (unshift k p) =
      ((3*p.2.2+6*(3*p.1-k)+6*(3*p.2.1-2*k) : ℤ) : ℝ) := by
    simp [third,unshift]; ring
  have eq1 : 3*first (unshift k p) =
      ((17*(3*p.1-k)-(3*p.2.2+6*(3*p.1-k)+6*(3*p.2.1-2*k)) : ℤ) : ℝ) := by
    simp [first,third,unshift]; ring
  have eq2 : 3*second (unshift k p) =
      ((17*(3*p.2.1-2*k)-(3*p.2.2+6*(3*p.1-k)+6*(3*p.2.1-2*k)) : ℤ) : ℝ) := by
    simp [second,third,unshift]; ring
  have scaled (v : ℝ) : |3*v| = 3*|v| := by rw [abs_mul]; norm_num
  dsimp [test]
  have bridge (i j l : ℤ) :
      |(i : ℝ)| + |(j : ℝ)| + |(l : ℝ)| ≤ 51 ↔ |i| + |j| + |l| ≤ 51 := by
    exact_mod_cast (Iff.rfl : |i| + |j| + |l| ≤ 51 ↔ _)
  rw [←bridge, ←eq1, ←eq2, ←eqc, scaled, scaled, scaled]
  constructor <;> intro h <;> linarith

def window : Finset Lattice :=
  (Finset.Icc (-1) 1) ×ˢ ((Finset.Icc (-1) 1) ×ˢ (Finset.Icc (-6) 6))

def points (k : ℤ) := window.filter (test k)

theorem complete_count (k : ℤ) (hk : k=0 ∨ k=1) (p : Lattice) :
    p ∈ points k ↔ unshift k p ∈ P := by
  rw [membership]
  simp only [points, Finset.mem_filter, and_iff_right_iff_imp]
  rcases p with ⟨x,y,z⟩
  dsimp [test, window]
  simp only [Finset.mem_product, Finset.mem_Icc]
  rintro h
  rcases hk with rfl | rfl <;> simp only [abs_eq_max_neg, max_def] at h <;>
    (split_ifs at h <;> omega)

theorem translation_counts : (points 0).card = 17 ∧ (points 1).card = 35 := by decide

theorem violates_double : 2 * (points 0).card < (points 1).card := by decide

def embed (p : Lattice) : Space := ![p.1, p.2.1, p.2.2]

theorem integral_generators (i : Fin 6) : ∃ p : Lattice, vertex i = embed p := by
  let v : Fin 6 → Lattice := ![(1,0,-6),(-1,0,6),(0,1,-6),(0,-1,6),(1,1,5),(-1,-1,-5)]
  use v i
  fin_cases i <;> norm_num [v,vertex,embed]

theorem full_dimensional : (0 : Space) ∈ interior P := by
  let f : Space → ℝ := fun p => |first p| + |second p| + |third p|
  have hc : Continuous f := by unfold f first second third; fun_prop
  have hopen : IsOpen {p | f p < 17} := isOpen_lt hc continuous_const
  have h0 : f 0 < 17 := by norm_num [f,first,second,third]
  rw [hull_eq_body, mem_interior_iff_mem_nhds]
  apply Filter.mem_of_superset (hopen.mem_nhds h0)
  intro p hp
  exact (show f p ≤ 17 from le_of_lt hp)

noncomputable def shift : Space := ![1/3, 2/3, 0]

noncomputable def latticeCount (s : Set Space) := {p : Lattice | embed p ∈ s}.ncard

/-- Both sides count the complete integer lattice in the actual closed convex hulls. -/
theorem geometric_counterexample :
    latticeCount P = 17 ∧ latticeCount ((fun x => x + shift) '' P) = 35 := by
  have h0 : {p : Lattice | embed p ∈ P} = (points 0 : Set Lattice) := by
    ext p
    rw [Finset.mem_coe, complete_count 0 (Or.inl rfl)]
    change embed p ∈ P ↔ unshift 0 p ∈ P
    simp [unshift,embed]
  have h1 : {p : Lattice | embed p ∈ (fun x => x + shift) '' P} = (points 1 : Set Lattice) := by
    ext p
    rw [Finset.mem_coe, complete_count 1 (Or.inr rfl)]
    change (∃ x ∈ P, x + shift = embed p) ↔ unshift 1 p ∈ P
    have heq : unshift 1 p + shift = embed p := by
      ext j; fin_cases j <;> norm_num [unshift,shift,embed]
    constructor
    · rintro ⟨x,hx,h⟩
      exact (add_right_cancel (h.trans heq.symm)) ▸ hx
    · exact fun h => ⟨_,h,heq⟩
  simpa only [latticeCount,h0,h1,Set.ncard_coe_finset] using translation_counts

#print axioms geometric_counterexample
#print axioms integral_generators
#print axioms full_dimensional
#print axioms hull_eq_body
#print axioms origin_symmetric
#print axioms complete_count
#print axioms translation_counts
#print axioms violates_double
end FreyerHenk
