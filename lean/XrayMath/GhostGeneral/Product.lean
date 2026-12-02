import XrayMath.GhostGeneral.Gauss

namespace XrayMath.GhostGeneral
open Polynomial
noncomputable section

/-- Ordinary coefficients have minimum z at tilt 1 and supporting bounds at
tilts 0 and L. The paper tilt is 1/L. -/
private def Profile (L : ℤ) (A : ℚ[X]) (l r : ℕ) : Prop :=
  ∃ z, FloorCost L 0 (z-r) A ∧ FloorCost L L (z+(L-1)*l) A ∧ FloorCost L 1 z A ∧
    ∃ i, A.coeff i ≠ 0 ∧ cost L 1 A i = z

private theorem profile_mul {L : ℤ} (pos : 1 < L) {A B : ℚ[X]} {a b c d : ℕ}
    (p : Profile L A a b) (q : Profile L B c d) : Profile L (A*B) (a+c) (b+d) := by
  obtain ⟨z,h₀,h₂,h₁,i,hi,ei⟩ := p
  obtain ⟨y,g₀,g₂,g₁,j,hj,ej⟩ := q
  obtain ⟨u,hu⟩ := minimum_exists L 1 (show A ≠ 0 by rintro rfl; simp at hi)
  obtain ⟨v,hv⟩ := minimum_exists L 1 (show B ≠ 0 by rintro rfl; simp at hj)
  have eu : cost L 1 A u = z := le_antisymm ((hu.2.1 i hi).trans_eq ei) (h₁ u hu.1)
  have ev : cost L 1 B v = y := le_antisymm ((hv.2.1 j hj).trans_eq ej) (g₁ v hv.1)
  refine ⟨z+y,?_,?_,floor_mul (by omega : 0 < L) h₁ g₁,u+v,(cost_mul_at (by omega : 0 < L) hu hv).1,?_⟩
  · convert floor_mul (by omega : 0 < L) h₀ g₀ using 1; push_cast; ring
  · convert floor_mul (by omega : 0 < L) h₂ g₂ using 1; push_cast; ring
  · rw [(cost_mul_at (by omega : 0 < L) hu hv).2,eu,ev]

private theorem quotient_profile {L : ℤ} (pos : 1 < L) {Q : ℚ[X]} (hn : Q ≠ 0) {q : ℕ} (hd : Q.natDegree ≤ q) :
    Profile L Q 0 q := by
  obtain ⟨j,hj⟩ := minimum_exists L 1 hn
  refine ⟨_,?_,?_,hj.2.1,j,hj.1,rfl⟩ <;> intro i hi
  all_goals
    have h := hj.2.1 i hi
    have := (le_natDegree_of_ne_zero hi).trans hd
    simp only [cost,one_mul,zero_mul,add_zero,Nat.cast_zero] at *
    first | omega | nlinarith [mul_nonneg (show 0 ≤ L-1 by omega) (Int.natCast_nonneg i)]

def factor (v : ℚ × ℚ) : ℚ[X] := C v.1 * X + C v.2

/-- Exactly the factors reducing to U after local primitive scaling. -/
def prefersU (v : ℚ × ℚ) : Prop :=
  v.2 = 0 ∨ (v.1 ≠ 0 ∧ padicValRat 2 v.1 < padicValRat 2 v.2)

instance (v : ℚ × ℚ) : Decidable (prefersU v) := inferInstanceAs (Decidable (_ ∨ _))

private theorem linear_profile {L : ℤ} (pos : 1 < L) (v : ℚ × ℚ) (nz : v ≠ 0) :
    Profile L (factor v) (if prefersU v then 1 else 0) (if prefersU v then 1 else 0) := by
  classical
  have c0 : (factor v).coeff 0 = v.2 := by simp [factor]
  have c1 : (factor v).coeff 1 = v.1 := by simp [factor]
  have bound (i : ℕ) (h : (factor v).coeff i ≠ 0) : i ≤ 1 :=
    (le_natDegree_of_ne_zero h).trans natDegree_linear_le
  by_cases hu : prefersU v
  · have hn : v.1 ≠ 0 := by
      rcases hu with h | h
      · exact fun e => nz (Prod.ext e h)
      · exact h.1
    simp only [ite_eq_left hu]
    refine ⟨cost L 1 (factor v) 1,?_,?_,?_,1,c1 ▸ hn,rfl⟩
    all_goals
      intro i hi
      have := bound i hi
      interval_cases i <;> simp [cost,c1,c0] at *
      rcases hu with e | ⟨_,e⟩ <;> first
        | contradiction
        | omega
        | nlinarith [mul_nonneg (show 0 ≤ L by omega) (show 0 ≤ padicValRat 2 v.2 - padicValRat 2 v.1 - 1 by omega)]
  · have hn : v.2 ≠ 0 := fun e => hu (Or.inl e)
    simp only [ite_eq_right hu]
    refine ⟨cost L 1 (factor v) 0,?_,?_,?_,0,c0 ▸ hn,rfl⟩
    all_goals
      intro i hi
      have := bound i hi
      interval_cases i <;> simp [cost,c1,c0] at *
      unfold prefersU at hu
      push Not at hu
      have le := hu.2 hi
      first | omega | nlinarith [mul_nonneg (show 0 ≤ L by omega) (sub_nonneg.mpr le)]

/-- Lemma 6 at t=1/L in the chart whose chosen class reduces to U. -/
theorem two_classes {L : ℤ} (pos : 1 < L) {m k : ℕ} (v : Fin m → ℚ × ℚ) (nz : ∀ i, v i ≠ 0)
    (Q : ℚ[X]) (qn : Q ≠ 0) (hd : Q.natDegree ≤ k-m) (hm : m ≤ k) :
    let A := (∏ i, factor (v i)) * Q
    let a := (Finset.univ.filter (fun i => prefersU (v i))).card
    ∃ J, Pivot L (divided A k) k J ∧ (L-1)*((a:ℤ)-J) ≤ L*binomialLoss k ∧
      (m:ℤ)-a-(k-J : ℕ) ≤ L*binomialLoss k := by
  classical
  intro A a
  have prod (s : Finset (Fin m)) :
      Profile L ((∏ i ∈ s, factor (v i))*Q) (s.filter (fun i => prefersU (v i))).card
        ((s.filter (fun i => prefersU (v i))).card + (k-m)) := by
    induction s using Finset.induction_on with
    | empty => simpa using quotient_profile pos qn hd
    | @insert i s hi ih =>
      have := profile_mul pos (linear_profile pos (v i) (nz i)) ih
      by_cases hu : prefersU (v i) <;>
        simpa [hi,Finset.filter_insert,hu,Finset.mem_filter,mul_assoc,Nat.add_assoc,
          Nat.add_comm,Nat.add_left_comm] using this
  obtain ⟨z,h₀,h₂,_,i,hi,ei⟩ := prod Finset.univ
  change A.coeff i ≠ 0 at hi
  have deg : A.natDegree ≤ k := by
    apply natDegree_mul_le.trans
    have := natDegree_prod_le (s := (Finset.univ : Finset (Fin m))) (f := fun i => factor (v i))
    have h : ∑ i, (factor (v i)).natDegree ≤ ∑ _ : Fin m, 1 :=
      Finset.sum_le_sum fun _ _ => natDegree_linear_le
    simp at h
    omega
  let S := (Finset.range (k+1)).filter (fun j => A.coeff j ≠ 0)
  have mem (j : ℕ) : j ∈ S ↔ j ≤ k ∧ A.coeff j ≠ 0 := by simp [S]
  have im := mem i |>.mpr ⟨(le_natDegree_of_ne_zero hi).trans deg,hi⟩
  let h := divided A k
  obtain ⟨l,hl,hmin⟩ := S.exists_min_image (weight L h) ⟨i,im⟩
  let T := S.filter (fun j => weight L h j = weight L h l)
  have tn : T.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨hl,rfl⟩⟩
  let J := T.min' tn
  have jmem := Finset.mem_filter.mp (T.min'_mem tn)
  obtain ⟨jk,jn⟩ := (mem J).mp jmem.1
  have denom (j : ℕ) (le : j ≤ k) : (k.choose j : ℚ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero le
  have minJ (j) (hj : j ∈ S) : weight L h J ≤ weight L h j := jmem.2 ▸ hmin j hj
  refine ⟨J,⟨jk,div_ne_zero jn (denom J jk),?_⟩,?_⟩
  · intro j hj hn
    have js := (mem j).mpr ⟨hj,left_ne_zero_of_mul (a := A.coeff j) (b := ((k.choose j : ℚ)⁻¹))
      (by simpa [h,divided,div_eq_mul_inv] using hn)⟩
    refine ⟨minJ j js,fun lt => lt_of_le_of_ne (minJ j js) fun eq => ?_⟩
    exact lt.not_ge (Finset.min'_le T j (Finset.mem_filter.mpr ⟨js,eq.symm.trans jmem.2⟩))
  · have identity (j) (hj : j ∈ S) :
        weight L h j = cost L 1 A j - L*(multiplicity 2 (k.choose j) : ℤ) := by
      obtain ⟨le,hn⟩ := (mem j).mp hj
      simp [weight,h,divided,padicValRat.div hn (denom j le),padicValRat.of_nat,cost]
      ring
    have comp := minJ i im
    rw [identity J jmem.1,identity i im] at comp
    change cost L 1 A i = z at ei
    rw [ei] at comp
    have low := h₂ J jn
    have high := h₀ J jn
    change z + (L-1)*(a : ℤ) ≤ cost L L A J at low
    change z - ((a+(k-m) : ℕ) : ℤ) ≤ cost L 0 A J at high
    have loss : multiplicity 2 (k.choose J) ≤ binomialLoss k :=
      Finset.le_sup (s := Finset.range (k+1)) (f := fun j => multiplicity 2 (k.choose j))
        (Finset.mem_range.mpr (by omega))
    simp only [cost,one_mul,zero_mul,add_zero,Nat.cast_add] at comp low high
    have mulLoss := mul_le_mul_of_nonneg_left (show (multiplicity 2 (k.choose J) : ℤ) ≤ binomialLoss k by exact_mod_cast loss) (show 0 ≤ L by omega)
    have nonneg := mul_nonneg (show 0 ≤ L by omega) (Int.natCast_nonneg (multiplicity 2 (k.choose i)))
    push_cast [Nat.cast_sub hm,Nat.cast_sub jk] at high ⊢
    constructor <;> linarith

#print axioms two_classes
end
end XrayMath.GhostGeneral
