import Mathlib

namespace ImagingRules

abbrev Site := ℤ × ℤ
abbrev Image := List Site
-- Repeating a site k times gives it amplitude k. Every ordered site pair
-- contributes one unit to its signed lag, so multiplicities are lag counts.
def ac (x : Image) : Multiset Site :=
  ↑(x.flatMap fun u => x.map fun v => (u.1 - v.1, u.2 - v.2))

def folded (p q : ℤ) (x : Image) : Multiset Site :=
  (ac x).map fun d => (d.1 % p, d.2 % q)

def diagA : Image := [(0,0),(2,2)]
def diagB : Image := [(0,2),(2,0)]
def box3 : Image := (List.range 3).flatMap fun i =>
  (List.range 3).map fun j => ((i : ℤ), (j : ℤ))

theorem oversamplingWitness :
    2 * (3*3) < 4*5 ∧ folded 4 5 diagA = folded 4 5 diagB ∧
    ac diagA ≠ ac diagB := by decide +kernel

-- Each diagonal fills the box. Cardinality of ac x is x.length squared.
-- The filter checks all binary objects directly, including other cardinalities.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem diagonalFullFibres :
    box3.sublists.filter (fun s => decide (ac s = ac diagA)) = [diagA] ∧
    box3.sublists.filter (fun s => decide (ac s = ac diagB)) = [diagB] := by
  decide +kernel

def ref (a : ℕ) (x : Image) := x ++ List.replicate a ((2,0) : Site)
def win : Image := [(0,0),(0,1),(1,0),(1,1)]
def holoA : Image := [(0,1),(1,1)]
def holoB : Image := [(0,1),(1,0)]

theorem pinholeBoundary :
    holoA ≠ holoB ∧ ac (ref 1 holoA) = ac (ref 1 holoB) ∧
    (win.sublists.map (fun x => ac (ref 2 x))).Nodup := by decide +kernel

def shape : Image := [(0,0),(1,0),(2,0),(0,1),(1,1)]
def weighted (s : Image) (w : List ℕ) : Image :=
  (s.zip w).flatMap fun (p,n) => List.replicate n p

-- Since the origin belongs to shape, every possible inversion shift is in shape.
theorem asymmetricWitness :
    let a := weighted shape [1,3,2,1,2]
    let b := weighted shape [2,3,1,2,1]
    a.toFinset = shape.toFinset ∧ b.toFinset = shape.toFinset ∧
    (a : Multiset Site) ≠ ↑b ∧ ac a = ac b ∧
    shape.all (fun t => decide ((shape.map (fun u =>
      (t.1-u.1,t.2-u.2))).toFinset ≠ shape.toFinset)) = true := by decide +kernel

def frame (x w : List ℕ) (s : ℕ) := w.zipWith (· * ·) (x.drop s)
def stripAC (v : List ℕ) := (List.range v.length).map fun d =>
  (v.zipWith (· * ·) (v.drop d)).sum
def scans (x w shifts : List ℕ) :=
  shifts.map fun s => stripAC (frame x w s)

theorem blindDistinctFrames :
    let x := [1,1,1,1,1,1,2,1,1]
    let w := [1,1,1,2,1]
    let y := [1,2,1,1,1,2,2,1,1]
    let v := [1,1,1,1,1]
    scans x w [0,2,4] = scans y v [0,2,4] ∧ (scans x w [0,2,4]).Nodup ∧
    frame x w 0 ≠ frame y v 0 ∧
    scans x w [1] ≠ scans y v [1] ∧ scans x w [3] ≠ scans y v [3] := by decide +kernel

theorem blindResidual :
    let x := [1,2,1,2,1,2,1,2,1]
    let w := [1,1,1,1,2]
    scans x w [0,1,2,3,4] = scans x w.reverse [0,1,2,3,4] ∧
    frame x w 0 ≠ frame x w.reverse 0 := by decide +kernel

-- Lag n-k for a sequence supported in [0,n].
def endLag (u : ℕ → ℝ) (n k : ℕ) :=
  ∑ i ∈ Finset.range (k+1), u i * u (n-k+i)

private theorem bits_of_residual {α a b c d : ℝ} (hα : 0 < α) (hne : α ≠ 1)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1)
    (eqn : b + a*α = d + c*α) : a = c ∧ b = d := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    first | exact ⟨rfl, rfl⟩ | (exfalso; rcases lt_or_gt_of_ne hne with h | h <;> linarith)

theorem binaryReferenceInjective (u v : ℕ → ℝ) (n : ℕ) (α : ℝ)
    (positive : 0 < α) (contrast : α ≠ 1)
    (leftU : u 0 = 1) (leftV : v 0 = 1)
    (rightU : u n = α) (rightV : v n = α)
    (bitsU : ∀ i, 0 < i → i < n → u i = 0 ∨ u i = 1)
    (bitsV : ∀ i, 0 < i → i < n → v i = 0 ∨ v i = 1)
    (data : ∀ k < n, endLag u n k = endLag v n k) :
    ∀ i ≤ n, u i = v i := by
  have pairs : ∀ k < n, u k = v k ∧ u (n-k) = v (n-k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      cases k with
      | zero => simp [leftU, leftV, rightU, rightV]
      | succ m =>
        have mid :
            ∑ i ∈ Finset.range m, u (i+1) * u (n-(m+1)+(i+1)) =
            ∑ i ∈ Finset.range m, v (i+1) * v (n-(m+1)+(i+1)) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' := Finset.mem_range.mp hi
          have hl := (ih (i+1) (by omega) (by omega)).1
          have hr := (ih (m-i) (by omega) (by omega)).2
          rw [hl, show n-(m+1)+(i+1) = n-(m-i) by omega, hr]
        have equality := data (m+1) hk
        unfold endLag at equality
        simp only [Finset.sum_range_succ (n := m+1)] at equality
        -- Split off the left endpoint of the remaining prefix on each side.
        simp only [Finset.sum_range_succ', Nat.add_zero, leftU, leftV, one_mul,
          show n-(m+1)+(m+1) = n by omega, rightU, rightV] at equality
        have h₁ := bitsU (m+1) (by omega) hk
        have h₂ := bitsV (m+1) (by omega) hk
        have h₃ := bitsU (n-(m+1)) (by omega) (by omega)
        have h₄ := bitsV (n-(m+1)) (by omega) (by omega)
        apply bits_of_residual positive contrast h₁ h₃ h₂ h₄
        linarith only [mid, equality]
  intro i hi
  rcases lt_or_eq_of_le hi with hi | rfl
  · exact (pairs i hi).1
  · rw [rightU, rightV]

#print axioms binaryReferenceInjective
#print axioms oversamplingWitness
#print axioms diagonalFullFibres
#print axioms pinholeBoundary
#print axioms asymmetricWitness
#print axioms blindDistinctFrames
#print axioms blindResidual
end ImagingRules
