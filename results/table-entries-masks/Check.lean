import Mathlib

namespace A17
abbrev Row := Finset (Fin 13)
-- Row supports encode binary rows; dot product over F₂ is overlap parity.
def Orthogonal (r : Fin 13 → Row) : Prop :=
  ∀ i j, (r i ∩ r j).card % 2 = if i = j then 1 else 0

def cyclicRows (i : Fin 13) : Row :=
  Finset.univ.filter fun j => (j-i : Fin 13) ∉ ([0,1,3,9] : List (Fin 13))

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

theorem cyclicRows_spec : Orthogonal cyclicRows ∧ ∀ i, (cyclicRows i).card = 9 := by
  unfold Orthogonal
  decide +kernel

theorem upper (r : Fin 13 → Row) (h : Orthogonal r) : ∃ i, (r i).card ≤ 9 := by
  by_contra! dense
  have oddRow (i) : (r i).card % 2 = 1 := by simpa using h i i
  have distinct (i j) (ne : i ≠ j) : (r i ∩ r j).card % 2 = 0 := by simpa [ne] using h i j
  have weights (i) : (r i).card = 11 := by
    have le : (r i).card ≤ 13 := by simpa using (r i).card_le_univ
    have odd := oddRow i
    specialize dense i
    by_contra bad
    have allRow := (r i).card_eq_iff_eq_univ.mp (by simpa using (show (r i).card = 13 by omega))
    obtain ⟨j,hj⟩ := exists_ne i
    have zero := distinct i j hj.symm
    rw [allRow, Finset.univ_inter] at zero
    have one := oddRow j
    omega
  let miss (i : Fin 13) := (r i)ᶜ
  let family := Finset.univ.image miss
  have inj : Function.Injective miss := by
    intro i j eq
    by_contra ne
    have same : r i = r j := compl_injective eq
    have zero := distinct i j ne
    rw [same, Finset.inter_self] at zero
    have one := oddRow j
    omega
  have sized : (family : Set Row).Sized 2 := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    simp [miss, Finset.card_compl, weights]
  have intersecting : (family : Set Row).Intersecting := by
    intro a ha b hb dis
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    have covers : r i ∪ r j = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro x
      by_contra absent
      have p := Finset.disjoint_left.mp dis
      simp only [Finset.mem_union, not_or] at absent
      exact p (show x ∈ miss i from Finset.mem_compl.mpr absent.1)
        (show x ∈ miss j from Finset.mem_compl.mpr absent.2)
    have count := Finset.card_union_add_card_inter (r i) (r j)
    rw [covers, weights, weights] at count
    simp at count
    by_cases eq : i = j
    · subst j
      simp [weights] at count
    · have zero := distinct i j eq
      omega
  have bound := Finset.erdos_ko_rado intersecting sized (by decide)
  change (Finset.univ.image miss).card ≤ (13-1).choose (2-1) at bound
  rw [Finset.card_image_of_injective _ inj] at bound
  norm_num [Nat.choose] at bound

theorem order13 : (∃ r, Orthogonal r ∧ ∀ i, 9 ≤ (r i).card) ∧
    (∀ r, Orthogonal r → ∃ i, (r i).card ≤ 9) :=
  ⟨⟨cyclicRows, cyclicRows_spec.1, fun i => (cyclicRows_spec.2 i).ge⟩, upper⟩

abbrev BinaryMatrix := Matrix (Fin 13) (Fin 13) (ZMod 2)
def supports (A : BinaryMatrix) (i : Fin 13) : Row :=
  Finset.univ.filter fun j => A i j = 1

theorem gramEntry (A : BinaryMatrix) (i j : Fin 13) :
    (A * A.transpose) i j = ((supports A i ∩ supports A j).card : ZMod 2) := by
  rw [Matrix.mul_apply]
  calc
    _ = ∑ k : Fin 13, (if k ∈ supports A i ∩ supports A j then (1 : ZMod 2) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      have bits : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases bits (A i k) with hi | hi <;> rcases bits (A j k) with hj | hj <;>
        simp [Matrix.transpose_apply, supports, hi, hj]
    _ = _ := by
      rw [Finset.sum_boole]
      congr 2
      ext k
      simp

theorem gram_iff (A : BinaryMatrix) : A * A.transpose = 1 ↔ Orthogonal (supports A) := by
  have zone : (1 : ZMod 2).val = 1 := by decide
  constructor
  · intro h i j
    have eq := congrArg (fun m : BinaryMatrix => m i j) h
    change (A * A.transpose) i j = (1 : BinaryMatrix) i j at eq
    rw [gramEntry, Matrix.one_apply] at eq
    have val := congrArg ZMod.val eq
    by_cases e : i = j <;> simpa [e, ZMod.val_natCast, zone] using val
  · intro h
    ext i j
    rw [gramEntry, Matrix.one_apply]
    apply ZMod.val_injective 2
    by_cases e : i = j <;> simpa [e, ZMod.val_natCast, zone] using h i j

theorem matrix_order13 :
    (∃ A : BinaryMatrix, A * A.transpose = 1 ∧ ∀ i, (supports A i).card = 9) ∧
    (∀ A : BinaryMatrix, A * A.transpose = 1 → ∃ i, (supports A i).card ≤ 9) := by
  let A : BinaryMatrix := fun i j => if j ∈ cyclicRows i then 1 else 0
  have rowsA : supports A = cyclicRows := by
    funext i
    ext j
    by_cases hj : j ∈ cyclicRows i <;> simp [A, supports, hj]
  exact ⟨⟨A, (gram_iff A).2 (by rw [rowsA]; exact cyclicRows_spec.1),
    by rw [rowsA]; exact cyclicRows_spec.2⟩,
    fun M h => upper _ ((gram_iff M).1 h)⟩

#print axioms matrix_order13

-- Every lag is checked against the exact integer overlap bounds.
def maskOK (v k : Nat) (d : List Nat) : Prop :=
  d.Nodup ∧ d.length = k ∧ (∀ i ∈ d, i < v) ∧
  ∀ s : Fin v, s.val ≠ 0 →
    let c := (d.filter (fun i => (i+s.val)%v ∈ d)).length
    k*(k-1)/(v-1) ≤ c ∧ c ≤ k*(k-1)/(v-1)+1

theorem mask21 : maskOK 56 21 [0,1,2,4,9,12,13,16,17,18,19,24,27,29,30,37,43,47,49,51,53] := by
  unfold maskOK
  decide +kernel
theorem mask22 : maskOK 56 22 [0,2,4,5,7,15,16,17,18,20,21,24,25,26,27,32,33,39,43,47,51,53] := by
  unfold maskOK
  decide +kernel

#print axioms order13
#print axioms mask21
#print axioms mask22
open Finset in
def overlaps (D : Finset (ZMod 56)) (s : ZMod 56) : Nat :=
  ((D ×ˢ D).filter fun xy => xy.2 - xy.1 = s).card

namespace Four
open Finset
abbrev π : ZMod 56 →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 56) _
def cls (r : ZMod 4) := univ.filter fun s : ZMod 56 => π s = r
def pop (D : Finset (ZMod 56)) (r : ZMod 4) := (D.filter fun x => π x = r).card
def budget (r : ZMod 4) := ∑ s ∈ cls r, if s = 0 then 20 else 7

lemma mass (D : Finset (ZMod 56)) (r : ZMod 4) :
    ∑ i : ZMod 4, pop D i * pop D (i+r) = ∑ s ∈ cls r, overlaps D s := by
  let P := (D ×ˢ D).filter fun xy => π (xy.2-xy.1) = r
  calc
    _ = ∑ i : ZMod 4, (P.filter fun xy => π xy.1 = i).card := by
      apply sum_congr rfl
      intro i _
      unfold pop
      rw [← card_product]
      congr 1
      ext ⟨x,y⟩
      simp only [P, mem_product, mem_filter, map_sub]
      constructor
      · rintro ⟨⟨hx,ex⟩,hy,ey⟩
        exact ⟨⟨⟨hx,hy⟩,by rw [ex,ey]; abel⟩,ex⟩
      · rintro ⟨⟨⟨hx,hy⟩,diff⟩,ex⟩
        exact ⟨⟨hx,ex⟩,hy,by rw [← ex, ← diff]; abel⟩
    _ = P.card := (card_eq_sum_card_fiberwise (s := P) (t := (univ : Finset (ZMod 4))) (f := fun xy : ZMod 56 × ZMod 56 => π xy.1)
      (fun _ _ => mem_univ _)).symm
    _ = _ := by
      unfold overlaps
      rw [sum_card_fiberwise_eq_card_filter]
      congr 1
      ext xy
      simp only [P, cls, mem_filter, mem_univ, true_and]

lemma zero (D : Finset (ZMod 56)) : overlaps D 0 = D.card := by
  unfold overlaps
  rw [← diag_card D, diag_eq_filter]
  congr 1
  ext xy
  simp [sub_eq_zero, eq_comm]

lemma bounds (D : Finset (ZMod 56)) (hw : D.card = 20)
    (h : ∀ s ≠ 0, overlaps D s ≤ 7) (r : ZMod 4) :
    ∑ i : ZMod 4, pop D i * pop D (i+r) ≤ budget r := by
  rw [mass]
  apply sum_le_sum
  intro s _
  by_cases hs : s=0
  · simp [hs, zero, hw]
  · simpa [hs] using h s hs

lemma no_populations : ∀ a b c : Fin 21,
    let x := a.val
    let y := b.val
    let z := c.val
    let w := 20-x-y-z
    x+y+z+w=20 → x*x+y*y+z*z+w*w ≤ 111 →
    x*y+y*z+z*w+w*x ≤ 98 → x*z+y*w+z*x+w*y ≤ 98 → False := by
  decide +kernel

end Four

open Four Finset in
theorem mask56_20_peak (D : Finset (ZMod 56)) (hw : D.card = 20) :
    ∃ s ≠ 0, 8 ≤ overlaps D s := by
  by_contra! bad
  have h (s) (hs : s ≠ 0) : overlaps D s ≤ 7 := by have := bad s hs; omega
  have b0 := bounds D hw h 0
  have b1 := bounds D hw h 1
  have b2 := bounds D hw h 2
  have z0 : budget 0 = 111 := by decide +kernel
  have z1 : budget 1 = 98 := by decide +kernel
  have z2 : budget 2 = 98 := by decide +kernel
  rw [z0] at b0
  rw [z1] at b1
  rw [z2] at b2
  have four (f : ZMod 4 → Nat) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f
  rw [four] at b0 b1 b2
  have sum : D.card = ∑ i, pop D i := card_eq_sum_card_fiberwise (f := π) (fun _ _ => mem_univ _)
  rw [hw,four] at sum
  have lt (i) : pop D i < 21 := by
    have le := card_filter_le D (fun x => π x = i)
    unfold pop
    omega
  have closing := no_populations ⟨_,lt 0⟩ ⟨_,lt 1⟩ ⟨_,lt 2⟩
  have last : 20-pop D 0-pop D 1-pop D 2 = pop D 3 := by omega
  dsimp only at closing
  rw [last] at closing
  exact closing sum.symm b0 b1 b2

#print axioms mask56_20_peak

theorem mask56_20_attains : ∃ D : Finset (ZMod 56), D.card = 20 ∧
    ∀ s ≠ 0, overlaps D s ≤ 8 := by
  refine ⟨{0,1,2,4,9,12,13,16,17,18,19,24,27,29,30,37,43,47,49,51}, ?_⟩
  decide +kernel

#print axioms mask56_20_attains
-- Additional cyclic mask witnesses.

theorem mask57_21 : maskOK 57 21 [0,3,5,6,7,8,10,14,16,17,19,22,23,32,34,38,39,40,44,52,53] := by
  unfold maskOK
  decide +kernel
#print axioms mask57_21

theorem mask57_22 : maskOK 57 22 [0,8,11,17,19,21,23,24,26,31,35,38,39,40,41,44,45,46,49,52,55,56] := by
  unfold maskOK
  decide +kernel
#print axioms mask57_22

theorem mask57_25 : maskOK 57 25 [0,3,7,9,11,19,20,21,23,24,26,28,29,31,34,35,37,38,39,43,44,50,53,55,56] := by
  unfold maskOK
  decide +kernel
#print axioms mask57_25

theorem mask57_26 : maskOK 57 26 [0,2,4,5,7,8,9,10,11,13,14,20,23,24,28,31,32,39,40,41,42,45,47,52,53,55] := by
  unfold maskOK
  decide +kernel
#print axioms mask57_26

theorem mask58_18 : maskOK 58 18 [0,2,4,7,8,10,11,17,18,23,27,28,29,31,43,45,53,57] := by
  unfold maskOK
  decide +kernel
#print axioms mask58_18

theorem mask58_20 : maskOK 58 20 [0,1,2,3,4,8,9,10,13,17,20,25,26,28,31,35,45,47,49,55] := by
  unfold maskOK
  decide +kernel
#print axioms mask58_20

theorem mask58_21 : maskOK 58 21 [0,2,4,5,6,7,9,10,17,19,20,24,25,28,29,35,37,41,49,51,57] := by
  unfold maskOK
  decide +kernel
#print axioms mask58_21

theorem mask58_24 : maskOK 58 24 [0,2,3,5,6,7,8,11,14,18,19,21,23,24,28,32,33,34,35,41,43,45,51,57] := by
  unfold maskOK
  decide +kernel
#print axioms mask58_24

theorem mask58_25 : maskOK 58 25 [0,1,2,6,8,9,13,14,15,17,18,24,25,27,28,29,31,32,34,37,39,47,49,53,55] := by
  unfold maskOK
  decide +kernel
#print axioms mask58_25

theorem mask58_26 : maskOK 58 26 [0,1,2,4,7,8,12,13,15,16,19,21,22,24,29,30,31,32,34,35,39,41,45,53,55,57] := by
  unfold maskOK
  decide +kernel
#print axioms mask58_26

theorem mask58_27 : maskOK 58 27 [0,1,4,5,6,7,9,10,12,13,19,20,21,23,24,25,28,30,32,35,37,38,41,47,49,55,57] := by
  unfold maskOK
  decide +kernel
#print axioms mask58_27

theorem mask59_18 : maskOK 59 18 [0,1,3,9,16,19,22,29,34,36,43,47,48,51,52,56,57,58] := by
  unfold maskOK
  decide +kernel
#print axioms mask59_18

theorem mask59_20 : maskOK 59 20 [3,4,11,12,15,17,20,29,30,33,39,40,44,46,48,49,50,51,54,56] := by
  unfold maskOK
  decide +kernel
#print axioms mask59_20

theorem mask59_24 : maskOK 59 24 [1,4,5,6,8,9,10,15,16,17,19,21,24,25,27,36,37,38,40,43,46,50,51,58] := by
  unfold maskOK
  decide +kernel
#print axioms mask59_24

theorem mask59_25 : maskOK 59 25 [0,2,3,9,10,13,14,15,17,21,23,26,27,29,32,36,37,45,47,48,52,54,55,56,57] := by
  unfold maskOK
  decide +kernel
#print axioms mask59_25

theorem mask60_20 : maskOK 60 20 [0,1,2,4,5,6,9,15,16,17,22,24,27,30,33,41,43,47,53,57] := by
  unfold maskOK
  decide +kernel
#print axioms mask60_20

theorem mask60_23 : maskOK 60 23 [0,1,3,4,5,6,7,10,12,18,19,20,21,25,28,29,31,33,38,41,45,49,55] := by
  unfold maskOK
  decide +kernel
#print axioms mask60_23

theorem mask60_24 : maskOK 60 24 [0,2,4,6,7,9,12,13,14,15,18,19,27,28,29,30,33,36,37,41,47,49,53,57] := by
  unfold maskOK
  decide +kernel
#print axioms mask60_24

theorem mask60_30 : maskOK 60 30 [0,1,2,10,11,12,13,16,17,18,19,21,22,24,25,26,27,30,31,34,37,38,39,41,44,49,51,53,55,57] := by
  unfold maskOK
  decide +kernel
#print axioms mask60_30

theorem mask61_19 : maskOK 61 19 [1,5,6,7,8,9,12,18,22,24,25,27,32,36,37,45,51,57,59] := by
  unfold maskOK
  decide +kernel
#print axioms mask61_19

theorem mask61_20 : maskOK 61 20 [0,2,4,13,15,19,21,22,25,26,27,29,32,35,36,37,44,47,56,60] := by
  unfold maskOK
  decide +kernel
#print axioms mask61_20

theorem mask61_23 : maskOK 61 23 [0,2,3,7,9,10,11,16,23,28,31,33,34,39,42,43,44,45,46,48,50,54,58] := by
  unfold maskOK
  decide +kernel
#print axioms mask61_23

theorem mask61_27 : maskOK 61 27 [0,2,5,7,9,10,14,20,22,23,27,33,34,35,37,38,39,40,41,43,44,47,49,52,53,59,60] := by
  unfold maskOK
  decide +kernel
#print axioms mask61_27

theorem mask61_29 : maskOK 61 29 [2,4,7,10,15,17,19,20,21,23,24,25,26,28,29,33,34,35,36,42,43,45,47,48,49,53,56,59,60] := by
  unfold maskOK
  decide +kernel
#print axioms mask61_29

theorem mask62_22 : maskOK 62 22 [2,6,7,9,13,15,16,23,33,35,36,37,41,46,47,48,50,52,53,56,59,61] := by
  unfold maskOK
  decide +kernel
#print axioms mask62_22

theorem mask62_26 : maskOK 62 26 [0,1,2,3,4,6,11,13,15,16,18,21,22,24,25,29,30,32,33,37,38,39,43,45,49,55] := by
  unfold maskOK
  decide +kernel
#print axioms mask62_26

theorem mask62_30 : maskOK 62 30 [0,1,3,4,5,6,9,12,14,17,19,20,21,22,23,24,27,30,31,32,34,37,38,39,43,44,53,55,57,59] := by
  unfold maskOK
  decide +kernel
#print axioms mask62_30

theorem mask63_22 : maskOK 63 22 [2,5,10,13,15,17,21,23,24,28,29,30,35,38,39,44,45,47,48,49,51,61] := by
  unfold maskOK
  decide +kernel
#print axioms mask63_22

-- Direct lag check for the additional perfect length-47 control class.
def controlWords : Fin 5 → List Nat :=
  ![[1,2,15,29], [1,11,36,46], [2,8,40,44], [4,22,25,43], [8,15,32,39]]

def cross47 (i j : Fin 5) (s : Fin 47) :=
  ((controlWords i).filter (fun x => (x+s.val)%47 ∈ controlWords j)).length

theorem extra_perfect47 :
    (∀ i, (controlWords i).length = 4 ∧ (controlWords i).Nodup ∧ ∀ x ∈ controlWords i, x < 47) ∧
    (∀ i (s : Fin 47), s ≠ 0 → cross47 i i s ≤ 2) ∧
    (∀ i j, i ≠ j → ∀ s, cross47 i j s ≤ 1) ∧
    (∀ s : Fin 47, s ≠ 0 → ∃ i, 0 < cross47 i i s) := by
  decide +kernel

#print axioms extra_perfect47
end A17
