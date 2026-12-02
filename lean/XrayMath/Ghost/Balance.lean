import XrayMath.Ghost.Coordinates

namespace XrayMath.Ghost
noncomputable section

private def energy (D : SevenDirections) : ℕ :=
  ∑ i, ∑ j, if i = j then 0 else padicValInt 2 (det (D i) (D j))

private def trimmedCount (T : Coordinates) (D : SevenDirections) : ℕ :=
  (Finset.univ.filter (fun i => bothEven (T.apply (D i)))).card

private theorem energy_change {T : Coordinates} {D : SevenDirections}
    (hd : Nonparallel D) (hT : T.delta ≠ 0) :
    (energy (T.views D) : ℤ) - energy D =
      42 * (padicValInt 2 T.delta : ℤ) - 12 * trimmedCount T D := by
  let w (i : Fin 7) : ℤ := if bothEven (T.apply (D i)) then 1 else 0
  let l : ℤ := padicValInt 2 T.delta
  have hw (i : Fin 7) : (padicValInt 2 (divisor (T.apply (D i))) : ℤ) = w i := by
    unfold divisor w
    split <;> norm_num [padicValInt, Nat.multiplicity_self]
  have nz (i : Fin 7) : divisor (T.apply (D i)) ≠ 0 := by unfold divisor; split <;> decide
  have term (i j : Fin 7) (hij : i ≠ j) :
      (padicValInt 2 (det (T.views D i) (T.views D j)) : ℤ) - padicValInt 2 (det (D i) (D j)) =
      l - w i - w j := by
    have h := congrArg (padicValInt 2) (T.pairwise_area D i j)
    rw [padicValInt.mul (mul_ne_zero (nz i) (nz j)) ((T.nonparallel hT hd) i j hij),
      padicValInt.mul (nz i) (nz j), padicValInt.mul hT (hd i j hij)] at h
    dsimp [l]
    rw [← hw, ← hw]
    omega
  have e : (energy (T.views D) : ℤ) - energy D =
      ∑ i, ∑ j, ((l - w i - w j) - if j = i then l - w i - w i else 0) := by
    unfold energy
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : i = j
    · subst j; simp
    · simpa [he, Ne.symm he] using term i j he
  rw [e]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hwSum : ∑ i, w i = trimmedCount T D := Finset.sum_boole _ _
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hwSum]
  dsimp [l]
  ring

/-- Direction families realized by disjoint matching sets of the given first colour size. -/
def Realized (n : ℕ) (D : SevenDirections) : Prop :=
  Nonparallel D ∧ ∃ F G : Finset Point, Disjoint F G ∧ F.card = n ∧ EqualXRays D F G

private theorem realized_change {n : ℕ} {D : SevenDirections} (h : Realized n D)
    (T : Coordinates) (hT : T.delta ≠ 0) : Realized n (T.views D) := by
  obtain ⟨hd,F,G,hfg,hc,hx⟩ := h
  refine ⟨T.nonparallel hT hd, F.image T.apply, G.image T.apply,
    (Finset.disjoint_image (T.injective hT)).mpr hfg, ?_, T.matching hT hx⟩
  rwa [Finset.card_image_of_injective _ (T.injective hT)]

private def evenCount (D : SevenDirections) (f : Direction → ℤ) :=
  (Finset.univ.filter (fun i => f (D i) % 2 = 0)).card

private theorem minimal_counts {D : SevenDirections} {n : ℕ} (h : Realized n D)
    (hmin : ∀ E, Realized n E → energy D ≤ energy E) :
    (∀ i, ¬bothEven (D i)) ∧ evenCount D Prod.fst ≤ 3 ∧ evenCount D Prod.snd ≤ 3 ∧
      evenCount D (fun p => p.1+p.2) ≤ 3 := by
  have bound (T : Coordinates) (ht : T.delta ≠ 0) : 12 * (trimmedCount T D : ℤ) ≤
      42 * padicValInt 2 T.delta := by
    have := energy_change h.1 ht
    have := hmin _ (realized_change h T ht)
    omega
  let idT : Coordinates := ⟨1,0,0,1⟩
  have hi := bound idT (by decide)
  have count0 : (Finset.univ.filter fun i => bothEven (D i)).card = 0 := by
    simp [idT, Coordinates.delta, Coordinates.apply, trimmedCount, padicValInt] at hi
    omega
  refine ⟨fun i he => ?_, ?_, ?_, ?_⟩
  · have := Finset.card_pos.mpr (show (Finset.univ.filter fun i => bothEven (D i)).Nonempty from
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩)
    omega
  all_goals
    first
    | have hb := bound ⟨1,0,0,2⟩ (by decide)
      change (Finset.univ.filter fun i => (D i).1 % 2 = 0).card ≤ 3
    | have hb := bound ⟨0,1,-2,0⟩ (by decide)
      change (Finset.univ.filter fun i => (D i).2 % 2 = 0).card ≤ 3
    | have hb := bound ⟨1,1,0,2⟩ (by decide)
      change (Finset.univ.filter fun i => ((D i).1+(D i).2) % 2 = 0).card ≤ 3
    norm_num [Coordinates.delta, Coordinates.apply, trimmedCount, bothEven, padicValInt] at hb
    simp only [← Int.dvd_iff_emod_eq_zero]
    omega

theorem balanced_realization {n : ℕ} {D : SevenDirections} (hD : Realized n D) :
    ∃ E, Realized n E ∧ Balanced E := by
  classical
  have hex : ∃ k, ∃ E, Realized n E ∧ energy E = k := ⟨_,D,hD,rfl⟩
  obtain ⟨E,hE,hmin⟩ := Nat.find_spec hex
  obtain ⟨hn,hx,hy,hz⟩ := minimal_counts hE (fun U hu => hmin ▸ Nat.find_min' hex ⟨U,hu,rfl⟩)
  let P (p : Direction) := p.1+p.2
  have htotal : evenCount E Prod.fst + evenCount E Prod.snd + evenCount E P = 7 := by
    have cnt (f : Direction → ℤ) : evenCount E f = ∑ i, (if f (E i) % 2 = 0 then 1 else 0 : ℕ) :=
      (Finset.sum_boole (R := ℕ) _ _).symm
    simp only [cnt]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    trans ∑ _i : Fin 7, 1
    · apply Finset.sum_congr rfl
      intro i _
      have he := hn i
      unfold bothEven at he
      dsimp [P]
      split_ifs <;> omega
    · simp
  have rotate (T : Coordinates) (hT : T.delta = 1)
      (hnT : ∀ i, ¬bothEven (T.apply (E i)))
      (hcount : evenCount (fun i => T.apply (E i)) Prod.snd = 3) :
      ∃ U, Realized n U ∧ Balanced U := by
    refine ⟨T.views E, realized_change hE T (by omega), ?_⟩
    have htrim (i : Fin 7) : T.views E i = T.apply (E i) := by simp [Coordinates.views,trim,hnT]
    have mod0 (a : ℤ) : (a : ZMod 2) = 0 ↔ a % 2 = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
      rfl
    constructor
    · simpa only [htrim, mod0, evenCount] using hcount
    · intro i he
      rw [htrim, mod0] at he
      have hne : ((T.views E i).1 : ZMod 2) ≠ 0 := by
        rw [htrim, ne_eq, mod0]
        exact fun ha => hnT i ⟨ha,he⟩
      exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ hne
  rcases show evenCount E Prod.fst = 3 ∨ evenCount E Prod.snd = 3 ∨ evenCount E P = 3 by
    change evenCount E P ≤ 3 at hz
    omega with h | h | h
  · apply rotate ⟨0,-1,1,0⟩ (by decide)
    · intro i he
      apply hn i
      simp [Coordinates.apply,bothEven] at he ⊢
      omega
    · simpa [evenCount, Coordinates.apply] using h
  · apply rotate ⟨1,0,0,1⟩ (by decide)
    · simpa [Coordinates.apply] using hn
    · simpa [evenCount, Coordinates.apply] using h
  · apply rotate ⟨1,0,1,1⟩ (by decide)
    · intro i he
      apply hn i
      simp [Coordinates.apply,bothEven] at he ⊢
      omega
    · simpa [P,evenCount, Coordinates.apply] using h

#print axioms balanced_realization
end
end XrayMath.Ghost
