import Mathlib

namespace AbsorbedSwitch

abbrev Row := Fin 13 → Bool
def u : Row := ![false,true,true,true,true,false,true,true,true,true,false,true,false]
def v : Row := ![true,false,false,true,true,false,false,false,false,false,false,false,true]

def reading {n : ℕ} (a : Fin n → Bool) (x : ℝ) : ℝ :=
  ((List.finRange n).map fun i => if a i then x ^ i.val else 0).sum

def quartic (x : ℝ) := x^4 - x^3 - x^2 - x + 1

private def low : ℚ := 1722083805739 / 1000000000000
private def high : ℚ := 1722083805740 / 1000000000000

theorem physical_root : ∃ x : ℝ, (low : ℝ) ≤ x ∧ x ≤ (high : ℝ) ∧ quartic x = 0 := by
  have hab : (low : ℝ) ≤ (high : ℝ) := by norm_num [low,high]
  have h := intermediate_value_Icc (f := quartic) hab (by unfold quartic; fun_prop)
  obtain ⟨x,hx,he⟩ := h (show (0 : ℝ) ∈ Set.Icc (quartic low) (quartic high) by
    constructor <;> norm_num [quartic,low,high])
  exact ⟨x,hx.1,hx.2,he⟩

private theorem same_at_root (x : ℝ) (hx : quartic x = 0) : reading u x = reading v x := by
  change [0,x^1,x^2,x^3,x^4,0,x^6,x^7,x^8,x^9,0,x^11,0].sum =
    [x^0,0,0,x^3,x^4,0,0,0,0,0,0,0,x^12].sum
  simp only [List.sum_cons, List.sum_nil, zero_add, add_zero]
  unfold quartic at hx
  linear_combination (-x^8 - x^6 - x^5 - x^3 - 1) * hx

private def weights : Fin 13 → ℕ :=
  ![1000000,1722083,2965572,5106964,8794621,15145074,26081087,44913818,
    77345359,133195190,229373281,395000012,680223125]

private theorem weight_bounds {x : ℝ} (hl : (low : ℝ) ≤ x) (hh : x ≤ (high : ℝ)) (i : Fin 13) :
    (weights i : ℝ) ≤ 1000000*x^i.val ∧ 1000000*x^i.val ≤ weights i + (1 : ℝ) := by
  have a : ∀ j : Fin 13, (weights j : ℚ) ≤ 1000000*low^j.val := by decide +kernel
  have b : ∀ j : Fin 13, 1000000*high^j.val ≤ weights j + (1 : ℚ) := by decide +kernel
  have pos : (0 : ℝ) ≤ low := by norm_num [low]
  constructor
  · calc
      _ ≤ 1000000*(low : ℝ)^i.val := by exact_mod_cast a i
      _ ≤ _ := by gcongr
  · calc
      _ ≤ 1000000*(high : ℝ)^i.val := by gcongr; exact pos.trans hl
      _ ≤ _ := by exact_mod_cast b i

section FiniteFiber

variable {n : ℕ} (w : Fin n → ℕ)

private def score (a : Fin n → Bool) (rs : List (Fin n)) : ℕ :=
  (rs.map fun i => if a i then w i else 0).sum

private theorem sandwich (a : Fin n → Bool) {x : ℝ}
    (hw : ∀ i : Fin n, (w i : ℝ) ≤ 1000000*x^i.val ∧ 1000000*x^i.val ≤ w i + (1 : ℝ))
    (rs : List (Fin n)) :
    let y := 1000000*(rs.map fun i => if a i then x^i.val else 0).sum
    (score w a rs : ℝ) ≤ y ∧ y ≤ score w a rs + (rs.length : ℝ) := by
  induction rs with
  | nil => simp [score]
  | cons i rs ih =>
    have h := hw i
    simp only [score,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    cases ha : a i <;> simp [ha] at * <;> constructor <;> linarith

private def candidates : List (Fin n) → ℕ → ℕ → List (List Bool)
  | [], lo, _ => if lo = 0 then [[]] else []
  | i :: rs, lo, hi =>
    ((candidates rs lo hi).map (false :: ·)) ++
    (if w i ≤ hi then
      (candidates rs (lo - w i) (hi - w i)).map (true :: ·) else [])

private theorem covered (a : Fin n → Bool) (rs : List (Fin n)) (lo hi : ℕ)
    (hl : lo ≤ score w a rs) (hh : score w a rs ≤ hi) : rs.map a ∈ candidates w rs lo hi := by
  induction rs generalizing lo hi with
  | nil =>
    have : lo = 0 := by simpa [score] using hl
    simp [this,candidates]
  | cons i rs ih =>
    cases ha : a i <;> simp [score,ha] at hl hh
    · apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,ih lo hi hl hh,by simp [ha]⟩
    · have fits : w i ≤ hi := by omega
      apply List.mem_append_right
      simp only [fits,ite_true]
      exact List.mem_map.mpr ⟨_,ih _ _ (by unfold score; omega) (by unfold score; omega),
        by simp [ha]⟩

-- Integer score uncertainty is at most one per occupied site.
private theorem fiber_of_scores {a u v : Fin n → Bool} {x : ℝ} {target : ℕ}
    (hw : ∀ i : Fin n, (w i : ℝ) ≤ 1000000*x^i.val ∧ 1000000*x^i.val ≤ w i + (1 : ℝ))
    (hu : score w u (List.finRange n) = target)
    (cert : candidates w (List.finRange n) (target-n) (target+n) =
      [(List.finRange n).map u, (List.finRange n).map v])
    (ha : reading a x = reading u x) : a = u ∨ a = v := by
  have h := sandwich w a hw (List.finRange n)
  have g := sandwich w u hw (List.finRange n)
  change _ ≤ 1000000*reading a x ∧ 1000000*reading a x ≤ _ at h
  change _ ≤ 1000000*reading u x ∧ 1000000*reading u x ≤ _ at g
  rw [ha] at h
  rw [hu] at g
  simp only [List.length_finRange] at g h
  have hl : target ≤ score w a (List.finRange n) + n := by
    exact_mod_cast (show (target : ℝ) ≤ score w a (List.finRange n) + (n : ℝ) by linarith)
  have hh : score w a (List.finRange n) ≤ target + n := by
    exact_mod_cast (show (score w a (List.finRange n) : ℝ) ≤ target + (n : ℝ) by linarith)
  have hm := covered w a (List.finRange n) (target-n) (target+n) (by omega) hh
  rw [cert] at hm
  simpa [funext_iff] using hm

end FiniteFiber

theorem fiber (a : Row) {x : ℝ} (hl : (low : ℝ) ≤ x) (hh : x ≤ (high : ℝ))
    (ha : reading a x = reading u x) : a = u ∨ a = v :=
  fiber_of_scores weights (target := 695124706) (weight_bounds hl hh)
    (by decide) (by decide +kernel) ha

def difference (i : Fin 13) : ℤ := (u i).toNat - ((v i).toNat : ℤ)

theorem neither_switch :
    (¬ ∀ i, difference i = difference (Fin.rev i)) ∧
    (¬ ∀ i, difference i = -difference (Fin.rev i)) ∧
    difference 0 ≠ 0 ∧ difference 12 ≠ 0 := by decide

theorem both_readings (x : ℝ) (h : 1 < x) (hx : quartic x = 0) :
    reading u x = reading v x ∧ reading u x⁻¹ = reading v x⁻¹ := by
  refine ⟨same_at_root x hx,same_at_root _ ?_⟩
  unfold quartic at *
  field_simp [ne_of_gt (lt_trans zero_lt_one h)]
  linarith

#print axioms physical_root
#print axioms both_readings
#print axioms fiber
#print axioms neither_switch

/-- A physical base and the complete fiber of its two opposed readings. -/
theorem counterexample : ∃ β : ℝ, 1 < β ∧ quartic β = 0 ∧ u ≠ v ∧
    ∀ a : Row, (reading a β = reading u β ∧ reading a β⁻¹ = reading u β⁻¹) ↔
      a = u ∨ a = v := by
  obtain ⟨β,hl,hh,hq⟩ := physical_root
  have hb : 1 < β := lt_of_lt_of_le (by norm_num [low]) hl
  obtain ⟨h₁,h₂⟩ := both_readings β hb hq
  refine ⟨β,hb,hq,by decide,fun a => ⟨fun h => fiber a hl hh h.1,?_⟩⟩
  rintro (rfl | rfl)
  · exact ⟨rfl,rfl⟩
  · exact ⟨h₁.symm,h₂.symm⟩

#print axioms counterexample
end AbsorbedSwitch

namespace AbsorbedSwitch.Short

def u : Fin 12 → Bool := ![false,true,true,false,true,false,false,false,false,false,false,true]
def v : Fin 12 → Bool := ![true,false,false,false,true,false,true,false,true,true,false,false]
def sextic (x : ℝ) := x^6 - x^4 - x^3 - x^2 + 1
private def low : ℚ := 1401268367939 / 1000000000000
private def high : ℚ := 1401268367940 / 1000000000000
private def weights : Fin 12 → ℕ :=
  ![1000000,1401268,1963553,2751464,3855540,5402646,
    7570558,10608383,14865192,20830124,29188594,40901054]

private theorem equal_at_root (x : ℝ) (h : sextic x = 0) : reading u x = reading v x := by
  change [0,x^1,x^2,0,x^4,0,0,0,0,0,0,x^11].sum =
    [x^0,0,0,0,x^4,0,x^6,0,x^8,x^9,0,0].sum
  simp only [List.sum_cons, List.sum_nil, zero_add, add_zero]
  unfold sextic at h
  linear_combination (x^5+x-1)*h

def difference (i : Fin 12) : ℤ := (u i).toNat - ((v i).toNat : ℤ)

theorem neither_switch :
    (¬ ∀ i, difference i = difference (Fin.rev i)) ∧
    (¬ ∀ i, difference i = -difference (Fin.rev i)) ∧
    difference 0 ≠ 0 ∧ difference 11 ≠ 0 := by decide

theorem counterexample : ∃ β : ℝ, 1 < β ∧ sextic β = 0 ∧ u ≠ v ∧
    ∀ a : Fin 12 → Bool, (reading a β = reading u β ∧ reading a β⁻¹ = reading u β⁻¹) ↔
      a = u ∨ a = v := by
  have hab : (low : ℝ) ≤ (high : ℝ) := by norm_num [low,high]
  have h := intermediate_value_Icc (f := sextic) hab (by unfold sextic; fun_prop)
  obtain ⟨β,⟨hl,hh⟩,hq⟩ := h (show (0 : ℝ) ∈ Set.Icc (sextic low) (sextic high) by
    constructor <;> norm_num [sextic,low,high])
  have hb : 1 < β := lt_of_lt_of_le (by norm_num [low]) hl
  have hw (i : Fin 12) :
      (weights i : ℝ) ≤ 1000000*β^i.val ∧ 1000000*β^i.val ≤ weights i + (1 : ℝ) := by
    have l : ∀ j : Fin 12, (weights j : ℚ) ≤ 1000000*low^j.val := by decide +kernel
    have r : ∀ j : Fin 12, 1000000*high^j.val ≤ weights j + (1 : ℚ) := by decide +kernel
    have pos : (0 : ℝ) ≤ low := by norm_num [low]
    constructor
    · calc
        _ ≤ 1000000*(low : ℝ)^i.val := by exact_mod_cast l i
        _ ≤ _ := by gcongr
    · calc
        _ ≤ 1000000*(high : ℝ)^i.val := by gcongr
        _ ≤ _ := by exact_mod_cast r i
  have hr : sextic β⁻¹ = 0 := by
    unfold sextic at *
    field_simp [ne_of_gt (lt_trans zero_lt_one hb)]
    linarith
  refine ⟨β,hb,hq,by decide,fun a => ⟨fun h =>
    fiber_of_scores weights (target := 48121415) hw (by decide) (by decide +kernel) h.1,?_⟩⟩
  rintro (rfl | rfl)
  · exact ⟨rfl,rfl⟩
  · exact ⟨(equal_at_root β hq).symm,(equal_at_root _ hr).symm⟩

#print axioms counterexample
#print axioms neither_switch
end AbsorbedSwitch.Short
