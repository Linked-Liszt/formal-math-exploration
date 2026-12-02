import XrayMath.Ghost.Coordinates
import XrayMath.GhostGeneral.Transport

namespace XrayMath.GhostGeneral
open Ghost (Point Direction det Coordinates bothEven divisor trim)
noncomputable section

abbrev Family (m : ℕ) := Fin m → Direction

def apart {m : ℕ} (D : Family m) := ∀ i j, i ≠ j → det (D i) (D j) ≠ 0

def views {m : ℕ} (T : Coordinates) (D : Family m) : Family m := fun i => trim (T.apply (D i))

private theorem area (T : Coordinates) (p q : Point) :
    divisor (T.apply p) * divisor (T.apply q) * det (trim (T.apply p)) (trim (T.apply q)) =
      T.delta * det p q := T.pairwise_area ![p,q,p,p,p,p,p] 0 1

private def energy {m : ℕ} (D : Family m) : ℕ :=
  ∑ i, ∑ j, if i = j then 0 else padicValInt 2 (det (D i) (D j))

private def count {m : ℕ} (T : Coordinates) (D : Family m) : ℕ :=
  (Finset.univ.filter (fun i => bothEven (T.apply (D i)))).card

private theorem energy_change {m : ℕ} {T : Coordinates} {D : Family m}
    (hd : apart D) (ht : T.delta ≠ 0) :
    (energy (views T D) : ℤ) - energy D =
      (m:ℤ)*(m-1)*(padicValInt 2 T.delta : ℤ) - 2*(m-1)*count T D := by
  let w (i : Fin m) : ℤ := if bothEven (T.apply (D i)) then 1 else 0
  let l : ℤ := padicValInt 2 T.delta
  have hw (i : Fin m) : (padicValInt 2 (divisor (T.apply (D i))) : ℤ) = w i := by
    unfold divisor w
    split <;> norm_num [padicValInt, Nat.multiplicity_self]
  have nz (i : Fin m) : divisor (T.apply (D i)) ≠ 0 := by unfold divisor; split <;> decide
  have term (i j : Fin m) (hij : i ≠ j) :
      (padicValInt 2 (det (views T D i) (views T D j)) : ℤ) - padicValInt 2 (det (D i) (D j)) =
      l - w i - w j := by
    have eq := area T (D i) (D j)
    have ne : det (views T D i) (views T D j) ≠ 0 := fun he =>
      mul_ne_zero ht (hd i j hij) (eq ▸ mul_eq_zero_of_right _ he)
    change divisor _ * divisor _ * det (views T D i) (views T D j) = _ at eq
    have h := congrArg (padicValInt 2) eq
    rw [padicValInt.mul (mul_ne_zero (nz i) (nz j)) ne,
      padicValInt.mul (nz i) (nz j),padicValInt.mul ht (hd i j hij)] at h
    dsimp [l]
    rw [← hw,← hw]
    omega
  have e : (energy (views T D) : ℤ) - energy D =
      ∑ i, ∑ j, ((l-w i-w j) - if j=i then l-w i-w i else 0) := by
    unfold energy
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : i=j
    · subst j; simp
    · simpa [he,Ne.symm he] using term i j he
  rw [e]
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have sum : ∑ i, w i = count T D := Finset.sum_boole _ _
  simp only [mul_sub,← Finset.mul_sum,sum]
  dsimp [l]
  ring

def evenCount {m : ℕ} (D : Family m) (f : Direction → ℤ) :=
  (Finset.univ.filter (fun i => f (D i) % 2 = 0)).card

/-- Balance any nonempty class of realizations closed under integral coordinate
changes followed by local primitive trimming. The final rotation puts a
largest residue class at U, where its second coefficient is even. -/
theorem balance {m : ℕ} (hm : 2 ≤ m) (R : Family m → Prop) (initial : ∃ D, R D)
    (sep : ∀ D, R D → apart D)
    (step : ∀ D, R D → ∀ T : Coordinates, T.delta ≠ 0 → R (views T D)) :
    ∃ E, R E ∧ (∀ i, ¬bothEven (E i)) ∧
      (m+2)/3 ≤ evenCount E Prod.snd ∧ 2*evenCount E Prod.snd ≤ m := by
  classical
  obtain ⟨D,hD⟩ := initial
  have hex : ∃ k, ∃ E, R E ∧ energy E = k := ⟨_,D,hD,rfl⟩
  obtain ⟨E,hE,he⟩ := Nat.find_spec hex
  have bound (T : Coordinates) (ht : T.delta ≠ 0) :
      2*(count T E : ℤ) ≤ (m:ℤ)*(padicValInt 2 T.delta : ℤ) := by
    have changeE := energy_change (sep E hE) ht
    have minE : energy E ≤ energy (views T E) := he ▸ Nat.find_min' hex ⟨_,step E hE T ht,rfl⟩
    have pos : 0 < (m:ℤ)-1 := by omega
    apply le_of_mul_le_mul_right _ pos
    nlinarith
  have hi := bound ⟨1,0,0,1⟩ (by decide)
  have count0 : (Finset.univ.filter fun i => bothEven (E i)).card = 0 := by
    simp [Coordinates.delta,Coordinates.apply,count,padicValInt] at hi
    omega
  have hn (i) : ¬bothEven (E i) := fun h => by
    have := Finset.card_pos.mpr (show (Finset.univ.filter fun i => bothEven (E i)).Nonempty from
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
    omega
  let P (v : Direction) := v.1+v.2
  have bounds : 2*evenCount E Prod.fst ≤ m ∧ 2*evenCount E Prod.snd ≤ m ∧ 2*evenCount E P ≤ m := by
    refine ⟨?_,?_,?_⟩
    all_goals
      first
      | change 2*(Finset.univ.filter fun i => (E i).1 % 2 = 0).card ≤ m
        have hb := bound ⟨1,0,0,2⟩ (by decide)
      | change 2*(Finset.univ.filter fun i => (E i).2 % 2 = 0).card ≤ m
        have hb := bound ⟨0,1,-2,0⟩ (by decide)
      | change 2*(Finset.univ.filter fun i => ((E i).1+(E i).2) % 2 = 0).card ≤ m
        have hb := bound ⟨1,1,0,2⟩ (by decide)
      norm_num [Coordinates.delta,Coordinates.apply,count,bothEven,padicValInt] at hb
      simp only [← Int.dvd_iff_emod_eq_zero]
      omega
  have total : evenCount E Prod.fst + evenCount E Prod.snd + evenCount E P = m := by
    have cnt (f : Direction → ℤ) : evenCount E f = ∑ i, (if f (E i) % 2 = 0 then 1 else 0 : ℕ) :=
      (Finset.sum_boole (R := ℕ) _ _).symm
    simp only [cnt,← Finset.sum_add_distrib]
    trans ∑ _i : Fin m, 1
    · apply Finset.sum_congr rfl
      intro i _
      have := hn i
      unfold bothEven at this
      dsimp [P]
      split_ifs <;> omega
    · simp
  have rotate (T : Coordinates) (hT : T.delta = 1) (prim : ∀ i, ¬bothEven (T.apply (E i)))
      (counts : (m+2)/3 ≤ evenCount (fun i => T.apply (E i)) Prod.snd ∧
        2*evenCount (fun i => T.apply (E i)) Prod.snd ≤ m) :
      ∃ U, R U ∧ (∀ i, ¬bothEven (U i)) ∧
        (m+2)/3 ≤ evenCount U Prod.snd ∧ 2*evenCount U Prod.snd ≤ m := by
    refine ⟨views T E,step E hE T (by omega),?_⟩
    have eq : views T E = fun i => T.apply (E i) := funext fun i => by simp [views,trim,prim]
    rw [eq]; exact ⟨prim,counts⟩
  rcases (show (m+2)/3 ≤ evenCount E Prod.fst ∨ (m+2)/3 ≤ evenCount E Prod.snd ∨
      (m+2)/3 ≤ evenCount E P by omega) with h | h | h
  · apply rotate ⟨0,-1,1,0⟩ (by decide)
    · intro i e; apply hn i; simp [Coordinates.apply,bothEven] at e ⊢; omega
    · simpa [evenCount,Coordinates.apply] using And.intro h bounds.1
  · apply rotate ⟨1,0,0,1⟩ (by decide)
    · simpa [Coordinates.apply] using hn
    · simpa [evenCount,Coordinates.apply] using And.intro h bounds.2.1
  · apply rotate ⟨1,0,1,1⟩ (by decide)
    · intro i e; apply hn i; simp [Coordinates.apply,bothEven] at e ⊢; omega
    · simpa [evenCount,Coordinates.apply,P] using And.intro h bounds.2.2

#print axioms balance
end
end XrayMath.GhostGeneral
