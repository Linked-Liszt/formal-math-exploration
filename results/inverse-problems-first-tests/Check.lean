import Mathlib

namespace FirstTests
open Matrix Unitary
abbrev M := Matrix (Fin 5) (Fin 5) ℝ

/-- The first three vertices form the independent triple. -/
def Matches (A : M) : Prop :=
  ∀ i j, i ≠ j → (A i j ≠ 0 ↔ 3 ≤ i.val ∨ 3 ≤ j.val)

private theorem threeRows (a b x y u v : ℝ)
    (ha : a ≠ 0) (hx : x ≠ 0) (hu : u ≠ 0)
    (h : a*x+b*y=0) (k : a*u+b*v=0) (t : x*u+y*v=0) : False := by
  have z : (a^2+b^2)*x*u = 0 := by
    linear_combination a*u*h - b*y*k + b^2*t
  exact (mul_ne_zero (mul_ne_zero (by positivity : a^2+b^2 ≠ 0) hx) hu) z

theorem noQuadratic (A : M) (sym : A.IsHermitian) (pat : Matches A) (s t : ℝ) :
    A*A ≠ s • A - t • (1 : M) := by
  intro h
  have entry (i j : Fin 5) : A j i = A i j := by
    simpa using sym.apply i j
  have dot (i j : Fin 5) (hi : i.val < 3) (hj : j.val < 3) (hij : i ≠ j) :
      A i 3 * A j 3 + A i 4 * A j 4 = 0 := by
    have zero (p q : Fin 5) (hp : p.val < 3) (hq : q.val < 3) (hne : p ≠ q) :
        A p q = 0 := by by_contra h'; have := (pat p q hne).mp h'; omega
    have term (p : Fin 5) (hp : p.val < 3) : A i p * A p j = 0 := by
      by_cases hip : i = p
      · subst p; rw [zero i j hi hj hij, mul_zero]
      · rw [zero i p hi hp hip, zero_mul]
    have he := congrFun (congrFun h i) j
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, hij,
      zero i j hi hj hij, term 0 (by decide), term 1 (by decide), term 2 (by decide),
      entry 3 j |>.symm, entry 4 j |>.symm] using he
  apply threeRows (A 0 3) (A 0 4) (A 1 3) (A 1 4) (A 2 3) (A 2 4)
  · exact (pat 0 3 (by decide)).mpr (by decide)
  · exact (pat 1 3 (by decide)).mpr (by decide)
  · exact (pat 2 3 (by decide)).mpr (by decide)
  · exact dot 0 1 (by decide) (by decide) (by decide)
  · exact dot 0 2 (by decide) (by decide) (by decide)
  · exact dot 1 2 (by decide) (by decide) (by decide)

/-- No pair of real numbers covers the spectrum (even if the pair repeats). -/
theorem atLeastThree (A : M) (sym : A.IsHermitian) (pat : Matches A) (a b : ℝ) :
    ∃ i, sym.eigenvalues i ≠ a ∧ sym.eigenvalues i ≠ b := by
  by_contra! h
  have diag : diagonal sym.eigenvalues * diagonal sym.eigenvalues =
      (a+b) • diagonal sym.eigenvalues - (a*b) • (1 : M) := by
    ext i j
    by_cases e : i=j
    · subst j
      simp only [diagonal_mul_diagonal, diagonal_apply_eq, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, one_apply_eq, mul_one]
      rcases eq_or_ne (sym.eigenvalues i) a with hi | hi
      · rw [hi]; ring
      · rw [h i hi]; ring
    · simp [e]
  apply noQuadratic A sym pat (a+b) (a*b)
  have spec : conjStarAlgAut ℝ _ sym.eigenvectorUnitary (diagonal sym.eigenvalues) = A := by
    simpa [RCLike.ofReal_real_eq_id] using sym.spectral_theorem.symm
  have eqn := congrArg (conjStarAlgAut ℝ _ sym.eigenvectorUnitary) diag
  simpa only [map_mul, map_sub, map_smul, map_one, spec] using eqn

#print axioms atLeastThree

def splitMatrix : M := !![2,0,0,1,1; 0,2,0,1,1; 0,0,2,1,1; 1,1,1,0,1; 1,1,1,1,0]

theorem splitWitness : Matches splitMatrix ∧ splitMatrix.IsHermitian ∧
    (splitMatrix + 1) * (splitMatrix - diagonal (fun _ => (2 : ℝ))) * (splitMatrix - diagonal (fun _ => (4 : ℝ))) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> norm_num [splitMatrix] at *
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [splitMatrix]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ, splitMatrix, Matrix.one_apply, Matrix.diagonal_apply]

def missing : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ p.1.val < 3 ∧ p.2.val < 3

theorem missingCount : missing.card = 5-2 := by decide

theorem missingNotBipartite (color : Fin 5 → Bool) :
    ∃ e ∈ missing, color e.1 = color e.2 := by
  by_cases a : color 0 = color 1
  · exact ⟨(0,1), by decide, a⟩
  by_cases b : color 0 = color 2
  · exact ⟨(0,2), by decide, b⟩
  refine ⟨(1,2), by decide, ?_⟩
  cases h : color 0 <;> cases k : color 1 <;> cases l : color 2 <;> simp_all

-- Literal (1.5) control. Opposite edge indices in the input sum to 5.
def gridLength : Nat → Int := fun i => [1,9,10,4,5,1][i]!
def gramDet (a b c d e f : Int) : Int :=
  let u := a+b-d
  let v := a+c-e
  let w := b+c-f
  8*a*b*c+2*u*v*w-2*(a*w*w+b*v*v+c*u*u)

def passesAssignment : List Nat → Bool
  | [i,j,k,l,m,n] => i+n == 5 || gramDet (gridLength i) (gridLength j)
      (gridLength k) (gridLength l) (gridLength m) (gridLength n) != 0
  | _ => false

def assignments : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | d+1, remaining => remaining.flatMap fun i =>
      (assignments d (remaining.erase i)).map (i :: ·)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem repeatedPass : (assignments 6 [0,1,2,3,4,5]).all passesAssignment = true := by
  decide +kernel

#print axioms splitWitness
#print axioms missingCount
#print axioms missingNotBipartite
#print axioms repeatedPass
end FirstTests
