import XrayMath.Ghost8.Coordinates

namespace XrayMath.Ghost8
open Ghost (Coordinates Point Direction det)
noncomputable section

private def energy (D : EightDirections) : ℕ :=
  ∑ i, ∑ j, if i = j then 0 else padicValInt 3 (det (D i) (D j))

private def trimmedCount (T : Coordinates) (D : EightDirections) : ℕ :=
  (Finset.univ.filter (fun i => divisiblePair (T.apply (D i)))).card

private theorem energy_change {T : Coordinates} {D : EightDirections}
    (hd : Nonparallel D) (hT : T.delta ≠ 0) :
    (energy (Coordinates.views T D) : ℤ) - energy D =
      56 * (padicValInt 3 T.delta : ℤ) - 14 * trimmedCount T D := by
  let w (i : Fin 8) : ℤ := if divisiblePair (T.apply (D i)) then 1 else 0
  let l : ℤ := padicValInt 3 T.delta
  have hw (i : Fin 8) : (padicValInt 3 (divisor (T.apply (D i))) : ℤ) = w i := by
    unfold divisor w
    split <;> norm_num [padicValInt, Nat.multiplicity_self]
  have nz (i : Fin 8) : divisor (T.apply (D i)) ≠ 0 := by unfold divisor; split <;> decide
  have term (i j : Fin 8) (hij : i ≠ j) :
      (padicValInt 3 (det (Coordinates.views T D i) (Coordinates.views T D j)) : ℤ) - padicValInt 3 (det (D i) (D j)) =
      l - w i - w j := by
    have h := congrArg (padicValInt 3) (Coordinates.pairwise_area T D i j)
    rw [padicValInt.mul (mul_ne_zero (nz i) (nz j)) ((Coordinates.nonparallel (T := T) hT hd) i j hij),
      padicValInt.mul (nz i) (nz j), padicValInt.mul hT (hd i j hij)] at h
    dsimp [l]
    rw [← hw, ← hw]
    omega
  have e : (energy (Coordinates.views T D) : ℤ) - energy D =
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
def Realized (n : ℕ) (D : EightDirections) : Prop :=
  Nonparallel D ∧ ∃ F G : Finset Point, Disjoint F G ∧ F.card = n ∧ EqualXRays D F G

private theorem realized_change {n : ℕ} {D : EightDirections} (h : Realized n D)
    (T : Coordinates) (hT : T.delta ≠ 0) : Realized n (Coordinates.views T D) := by
  obtain ⟨hd,F,G,hfg,hc,hx⟩ := h
  refine ⟨Coordinates.nonparallel (T := T) hT hd, F.image T.apply, G.image T.apply,
    (Finset.disjoint_image (T.injective hT)).mpr hfg, ?_, Coordinates.matching (T := T) hT hx⟩
  rwa [Finset.card_image_of_injective _ (T.injective hT)]

def classCount (D : EightDirections) (f : Direction → ℤ) :=
  (Finset.univ.filter (fun i => f (D i) % 3 = 0)).card

def Balanced (D : EightDirections) : Prop :=
  (∀ i, ¬divisiblePair (D i)) ∧ classCount D Prod.fst ≤ 4 ∧ classCount D Prod.snd ≤ 4 ∧
    classCount D (fun p => p.1+p.2) ≤ 4 ∧ classCount D (fun p => p.1-p.2) ≤ 4

private theorem minimal_counts {D : EightDirections} {n : ℕ} (h : Realized n D)
    (hmin : ∀ E, Realized n E → energy D ≤ energy E) :
    Balanced D := by
  have bound (T : Coordinates) (ht : T.delta ≠ 0) : 14 * (trimmedCount T D : ℤ) ≤
      56 * padicValInt 3 T.delta := by
    have := energy_change h.1 ht
    have := hmin _ (realized_change h T ht)
    omega
  let idT : Coordinates := ⟨1,0,0,1⟩
  have hi := bound idT (by decide)
  have count0 : (Finset.univ.filter fun i => divisiblePair (D i)).card = 0 := by
    simp [idT, Ghost.Coordinates.delta, Ghost.Coordinates.apply, trimmedCount, padicValInt] at hi
    omega
  refine ⟨fun i he => ?_, ?_, ?_, ?_, ?_⟩
  · have := Finset.card_pos.mpr (show (Finset.univ.filter fun i => divisiblePair (D i)).Nonempty from
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩)
    omega
  all_goals
    first
    | have hb := bound ⟨1,0,0,3⟩ (by decide)
      change (Finset.univ.filter fun i => (D i).1 % 3 = 0).card ≤ 4
    | have hb := bound ⟨0,1,-3,0⟩ (by decide)
      change (Finset.univ.filter fun i => (D i).2 % 3 = 0).card ≤ 4
    | have hb := bound ⟨1,1,0,3⟩ (by decide)
      change (Finset.univ.filter fun i => ((D i).1+(D i).2) % 3 = 0).card ≤ 4
    | have hb := bound ⟨1,-1,0,3⟩ (by decide)
      change (Finset.univ.filter fun i => ((D i).1-(D i).2) % 3 = 0).card ≤ 4
    norm_num [sub_eq_add_neg, Ghost.Coordinates.delta, Ghost.Coordinates.apply, trimmedCount, divisiblePair, padicValInt] at hb
    simp only [← Int.dvd_iff_emod_eq_zero, sub_eq_add_neg]
    omega

theorem balanced_realization {n : ℕ} {D : EightDirections} (hD : Realized n D) :
    ∃ E, Realized n E ∧ Balanced E := by
  classical
  have hex : ∃ k, ∃ E, Realized n E ∧ energy E = k := ⟨_,D,hD,rfl⟩
  obtain ⟨E,hE,hmin⟩ := Nat.find_spec hex
  exact ⟨E,hE,minimal_counts hE (fun U hu => hmin ▸ Nat.find_min' hex ⟨U,hu,rfl⟩)⟩

#print axioms balanced_realization
end
end XrayMath.Ghost8
