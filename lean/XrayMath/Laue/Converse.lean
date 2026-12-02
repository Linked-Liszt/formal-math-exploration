import XrayMath.Laue.Dimension

namespace XrayMath.Laue
noncomputable section
open Module

theorem exists_adapted (H : Set Vec) : ∃ b U, Adapted H b U := by
  classical
  obtain ⟨S,hSH,_,hspan,hli⟩ := exists_linearIndepOn_id_extension
    (linearIndependent_empty ℝ Vec) (Set.empty_subset H)
  let B := Basis.extend hli
  let b := B.reindex (B.indexEquiv (Pi.basisFun ℝ I))
  let U := Finset.univ.filter (fun i => b i ∈ S)
  have cover : S ⊆ b '' (U : Set I) := by
    intro v hv
    have he : v ∈ Set.range b := by
      rw [Basis.range_reindex,Basis.range_extend]
      exact hli.subset_extend _ hv
    obtain ⟨i,rfl⟩ := he
    exact ⟨i,by simpa [U] using hv,rfl⟩
  refine ⟨b,U,fun i hi => hSH (by simpa [U] using hi),?_⟩
  intro v hv i hi
  by_contra hn
  exact hi ((b.mem_span_image.mp (Submodule.span_mono cover (hspan hv)))
    (Finsupp.mem_support_iff.mpr hn))

private def Edge (H : Set Vec) (b : Basis I ℝ Vec) (i j : I) :=
  ∃ v ∈ H, b.repr v i ≠ 0 ∧ b.repr v j ≠ 0

private theorem fork_frame {H b} (hb : ∀ i, b i ∈ H) {i j k : I}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (e : Edge H b i j) (f : Edge H b i k) : HasFrame H := by
  classical
  obtain ⟨x,hx,xi,xj⟩ := e
  obtain ⟨y,hy,yi,yk⟩ := f
  have cover (l : I) : l = i ∨ l = j ∨ l = k :=
    (by decide : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → d = a ∨ d = b ∨ d = c)
      i j k l ij ik jk
  by_cases xk : b.repr x k ≠ 0
  · exact ⟨b,hb,x,hx,fun l => by rcases cover l with rfl|rfl|rfl <;> assumption⟩
  by_cases yj : b.repr y j ≠ 0
  · exact ⟨b,hb,y,hy,fun l => by rcases cover l with rfl|rfl|rfl <;> assumption⟩
  push Not at xk yj
  let w : I → Vec := ![x,b j,b k]
  have coordinates (a : I → ℝ) (z : Vec) (eq : ∑ l, a l • w l = z) (l : I) :
      a 0 * b.repr x l + (if j = l then a 1 else 0) +
        (if k = l then a 2 else 0) = b.repr z l := by
    have he := congrArg (fun v => b.repr v l) eq
    simpa [w, Fin.sum_univ_three, b.repr_self,Finsupp.single_apply, mul_ite] using he
  have ind : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro a eq l
    have ei := coordinates a 0 eq i
    have ej := coordinates a 0 eq j
    have ek := coordinates a 0 eq k
    simp [ij.symm,ik.symm,xi] at ei
    simp [jk.symm,ei] at ej
    simp [jk,ei] at ek
    fin_cases l <;> assumption
  let d := basisOfLinearIndependentOfCardEqFinrank ind (by simp [Vec,I])
  have dw : ⇑d = w := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨d,fun l => by rw [dw]; fin_cases l <;> first | exact hx | apply hb, y,hy,?_⟩
  let a : I → ℝ := fun l => d.repr y l
  have sum : ∑ l, a l • w l = y := by simpa only [← dw] using d.sum_repr y
  have ei := coordinates a y sum i
  have ej := coordinates a y sum j
  have ek := coordinates a y sum k
  simp [ij.symm,ik.symm] at ei
  simp [jk.symm,yj] at ej
  simp [jk,xk] at ek
  have h0 : a 0 ≠ 0 := by intro z; simp [z,yi.symm] at ei
  have h1 : a 1 ≠ 0 := by intro z; simp [z,h0,xj] at ej
  intro l
  change a l ≠ 0
  fin_cases l <;> first | exact h0 | exact h1 | exact ek ▸ yk

private theorem isolated {H : Set Vec} {b : Basis I ℝ Vec} (hb : ∀ i, b i ∈ H)
    (hn : ¬ HasFrame H) : ∃ i : I, ∀ j, i ≠ j → ¬ Edge H b i j := by
  have sym {i j} : Edge H b i j → Edge H b j i := by
    rintro ⟨x,hx,hi,hj⟩; exact ⟨x,hx,hj,hi⟩
  have no {i j k} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (e : Edge H b i j) (f : Edge H b i k) := hn (fork_frame hb ij ik jk e f)
  by_cases h01 : Edge H b 0 1
  · refine ⟨2,fun j h e => ?_⟩
    fin_cases j
    · exact no (by decide) (by decide) (by decide) h01 (sym e)
    · exact no (by decide) (by decide) (by decide) (sym h01) (sym e)
    · exact h rfl
  by_cases h02 : Edge H b 0 2
  · refine ⟨1,fun j h e => ?_⟩
    fin_cases j
    · exact h01 (sym e)
    · exact h rfl
    · exact no (by decide) (by decide) (by decide) (sym h02) (sym e)
  refine ⟨0,fun j h e => ?_⟩
  fin_cases j
  · exact h rfl
  · exact h01 e
  · exact h02 e

theorem converse_result : ConverseTarget := by
  classical
  intro H A hn
  obtain ⟨b,U,ad⟩ := exists_adapted H
  rw [dimension_result H A b U ad]
  by_cases hu : U = Finset.univ
  · subst U
    obtain ⟨i,hi⟩ := isolated (fun j => ad.1 j (Finset.mem_univ _)) hn
    let C := components H b Finset.univ
    let flag : C → Prop := Quot.lift (fun j => j.val = i) (by
      intro a d edge
      apply propext
      constructor
      · rintro eq
        by_contra ne
        exact hi d (Ne.symm ne) (eq ▸ edge : Edge H b i d)
      · rintro eq
        by_contra ne
        obtain ⟨v,hv,ha,hd⟩ := edge
        exact hi a (Ne.symm ne) ⟨v,hv,eq ▸ hd,ha⟩)
    obtain ⟨j,hj⟩ := exists_ne i
    let ix (l : I) : C := Quot.mk _ ⟨l,Finset.mem_univ _⟩
    have ne : ix i ≠ ix j := fun eq => hj (congrArg flag eq ▸ (rfl : i = i) : flag (ix j))
    letI : Finite C := Quot.finite _
    letI := Fintype.ofFinite C
    have bound : 1 < Nat.card C := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card_iff.mpr ⟨_,_,ne⟩
    exact le_trans bound (Nat.le_add_right _ _)
  · have h := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hu)
    simp [I] at h
    omega

end
end XrayMath.Laue
