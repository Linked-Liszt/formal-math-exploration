import XrayMath.Ghost8.Statement

namespace XrayMath.Ghost8
open Polynomial
abbrev F₃ := ZMod 3

/-- Low coefficient first. Each step multiplies by X+t. -/
private def factors (t : F₃) : ℕ → List F₃ → List F₃
  | 0, l => l
  | n+1, l =>
    let p := factors t n l
    List.zipWithAll (fun a b => a.getD 0 + b.getD 0) (0 :: p) (p.map (t * ·))

private theorem factors_spec (t : F₃) (n : ℕ) (l : List F₃) :
    ofCoeffList (factors t n l) = (X + C t)^n * ofCoeffList l := by
  induction n with
  | zero => simp [factors]
  | succ n ih =>
    rw [factors, ofCoeffList_zipWithAll_add, ofCoeffList_zero_cons, ofCoeffList_map_mul, ih]
    ring

def entries (a b c : ℕ) (k : ℕ) : F₃ :=
  ((280 / Nat.choose 8 k : ℕ) : F₃) *
    (factors 2 c (factors 1 b (factors 0 a [1]))).getD k 0

theorem entries_spec (a b c k : ℕ) :
    entries a b c k = ((280 / Nat.choose 8 k : ℕ) : F₃) *
      (((X : F₃[X])^a * (X+1)^b * (X+C 2)^c).coeff k) := by
  unfold entries
  rw [← coeff_ofCoeffList, factors_spec, factors_spec, factors_spec]
  congr 2
  simp [ofCoeffList, mul_comm, mul_left_comm]

private def det3 (A : Matrix (Fin 3) (Fin 3) F₃) :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
  A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

private def det4 (A : Matrix (Fin 4) (Fin 4) F₃) :=
  ∑ j : Fin 4, (-1 : F₃)^j.val * A 0 j * det3 (A.submatrix Fin.succ j.succAbove)

private theorem det4_spec (A : Matrix (Fin 4) (Fin 4) F₃) : det4 A = A.det := by
  rw [Matrix.det_succ_row_zero]
  simp only [Matrix.det_fin_three, det4, det3]

private def rows : List (Fin 4 → Fin 6) :=
  [![1,2,3,4], ![0,1,4,5], ![0,1,2,5], ![0,3,4,5]]

private def principal : List (Fin 4 → Fin 5) :=
  [![0,1,3,4], ![0,1,2,4], ![0,2,3,4]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem finite_check : ∀ a b c : Fin 5,
    4 ≤ a.val+b.val+c.val → a.val+b.val+c.val ≤ 8 →
    (rows.any (fun r => det4 (fun i j => entries a b c ((r i).val+j.val)) ≠ 0)) = true ∧
    (principal.any (fun r => det4 (fun i j => entries a b c ((r i).val+(r j).val)) ≠ 0)) = true := by
  decide

set_option maxHeartbeats 2000000 in
theorem residue_minors {a b c d : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4)
    (hd : d ≤ 4) (sum : a+b+c+d = 8) :
    (∃ r : Fin 4 → Fin 6, (Matrix.det (Matrix.of fun i j : Fin 4 => entries a b c ((r i).val+j.val))) ≠ 0) ∧
    (∃ r : Fin 4 → Fin 5, (Matrix.det (Matrix.of fun i j : Fin 4 => entries a b c ((r i).val+(r j).val))) ≠ 0) := by
  obtain ⟨h₃,h₄⟩ := finite_check ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ (by dsimp; omega) (by dsimp; omega)
  obtain ⟨r,_,hr⟩ := List.any_eq_true.mp h₃
  obtain ⟨s,_,hs⟩ := List.any_eq_true.mp h₄
  refine ⟨⟨r,?_⟩, ⟨s,?_⟩⟩
  · rw [← det4_spec]
    exact of_decide_eq_true hr
  · rw [← det4_spec]
    exact of_decide_eq_true hs

#print axioms residue_minors
end XrayMath.Ghost8
