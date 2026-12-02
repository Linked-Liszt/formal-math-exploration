import XrayMath.GhostGeneral.Balance

namespace XrayMath.GhostGeneral
open Ghost (Coordinates Direction bothEven det divisor trim)
noncomputable section

def ratPoint (p : Direction) : ℚ × ℚ := (p.1,p.2)

def Represents {m : ℕ} (v : Fin m → ℚ × ℚ) (D : Family m) : Prop :=
  ∃ (T : Change) (c : Fin m → ℚ), T.delta ≠ 0 ∧ (∀ i, c i ≠ 0) ∧
    ∀ i, T.act (v i) = c i • ratPoint (D i)

private theorem initial {m : ℕ} (v : Fin m → ℚ × ℚ) : ∃ D, Represents v D := by
  let integer (p : ℚ × ℚ) : Direction := (p.1.num*p.2.den,p.2.num*p.1.den)
  let scale (p : ℚ × ℚ) : ℚ := ((p.1.den : ℚ)*p.2.den)⁻¹
  refine ⟨integer ∘ v,⟨1,0,0,1⟩,scale ∘ v,by norm_num [Change.delta],fun i => ?_,fun i => ?_⟩
  · simp [scale,(v i).1.den_ne_zero,(v i).2.den_ne_zero]
  · simp only [Function.comp_apply]
    obtain ⟨x,y⟩ := v i
    ext <;> simp [integer,scale,Change.act,ratPoint] <;>
      field_simp [x.den_ne_zero,y.den_ne_zero] <;>
      simp [← Rat.mul_den_eq_num]

private theorem next_chart {m : ℕ} {v : Fin m → ℚ × ℚ} {D : Family m} (h : Represents v D)
    (S : Coordinates) (hs : S.delta ≠ 0) : Represents v (views S D) := by
  obtain ⟨T,c,ht,hc,h⟩ := h
  let U : Change := ⟨S.a*T.a+S.b*T.c,S.a*T.b+S.b*T.d,S.c*T.a+S.d*T.c,S.c*T.b+S.d*T.d⟩
  have detU : U.delta = (S.delta : ℚ)*T.delta := by simp [U,Coordinates.delta,Change.delta]; ring
  refine ⟨U,fun i => c i * divisor (S.apply (D i)),detU ▸ mul_ne_zero (by exact_mod_cast hs) ht,
    fun i => mul_ne_zero (hc i) (by unfold divisor; split <;> norm_num),fun i => ?_⟩
  have restore (p : Direction) : (divisor p : ℚ) • ratPoint (trim p) = ratPoint p := by
    by_cases he : bothEven p
    · have h₁ := he.1; have h₂ := he.2
      ext <;> simp [divisor,trim,he,ratPoint] 
      · simpa only [Int.cast_mul,Int.cast_ofNat] using congrArg (fun z : ℤ => (z : ℚ)) (show 2*(p.1/2) = p.1 by omega)
      · simpa only [Int.cast_mul,Int.cast_ofNat] using congrArg (fun z : ℤ => (z : ℚ)) (show 2*(p.2/2) = p.2 by omega)
    · simp [divisor,trim,he]
  rw [views, mul_smul,restore]
  have x := congrArg Prod.fst (h i)
  have y := congrArg Prod.snd (h i)
  simp [Change.act,ratPoint] at x y
  ext <;> simp [U,Change.act,ratPoint,Coordinates.apply] <;>
    first | linear_combination (S.a:ℚ)*x+(S.b:ℚ)*y | linear_combination (S.c:ℚ)*x+(S.d:ℚ)*y

private theorem separated {m : ℕ} {v : Fin m → ℚ × ℚ}
    (sep : ∀ i j, i ≠ j → (v i).1*(v j).2 ≠ (v i).2*(v j).1)
    (D : Family m) (h : Represents v D) : apart D := by
  obtain ⟨T,c,ht,_,h⟩ := h
  intro i j ne eq
  apply mul_ne_zero ht (sub_ne_zero.mpr (sep i j ne))
  calc
    _ = (T.act (v i)).1*(T.act (v j)).2-(T.act (v i)).2*(T.act (v j)).1 := by simp [Change.act,Change.delta]; ring
    _ = 0 := by
      rw [h i,h j]
      have e : ((D i).1:ℚ)*(D j).2 - ((D i).2:ℚ)*(D j).1 = 0 := by exact_mod_cast eq
      simp [ratPoint]; linear_combination c i*c j*e

theorem prefersU_iff (p : Direction) (primitive : ¬bothEven p) :
    prefersU (ratPoint p) ↔ p.2 % 2 = 0 := by
  have vzero (z : ℤ) : padicValInt 2 z = 0 ↔ z = 0 ∨ z % 2 ≠ 0 := by
    rw [padicValInt.eq_zero_iff,Int.dvd_iff_emod_eq_zero]; norm_num
  have h₁ := vzero p.1
  have h₂ := vzero p.2
  unfold bothEven at primitive
  simp only [prefersU,ratPoint,padicValRat.of_int,Int.cast_eq_zero,Nat.cast_lt]
  norm_cast
  omega

theorem balanced_chart {m : ℕ} (hm : 2 ≤ m) (v : Fin m → ℚ × ℚ)
    (sep : ∀ i j, i ≠ j → (v i).1*(v j).2 ≠ (v i).2*(v j).1) :
    ∃ D, Represents v D ∧ (∀ i, ¬bothEven (D i)) ∧
      (m+2)/3 ≤ evenCount D Prod.snd ∧ 2*evenCount D Prod.snd ≤ m :=
  balance hm (Represents v) (initial v) (separated sep) (fun _ => next_chart)

#print axioms balanced_chart
end
end XrayMath.GhostGeneral
